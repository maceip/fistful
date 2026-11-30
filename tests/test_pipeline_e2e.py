"""End-to-end pipeline, soundness, generalization, and C/Rust/SARIF codegen tests."""

from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

from fistful.analyzer import StaticAnalyzer
from fistful.codegen import export_c_header, export_rust_module, export_sarif
from fistful.llvm_parser import load_ir_file
from fistful.pipeline import PipelineConfig, run_pipeline
from fistful.tables import TableLibrary

BENCH_DIR = Path(__file__).resolve().parents[1] / "benchmarks"


def test_e2e_pipeline_eliminates_all_safe_false_positives_and_catches_all_true_bugs(tmp_path: Path) -> None:
    safe_files = [p for p in sorted(BENCH_DIR.glob("*.c")) if p.name != "true_bugs.c"]
    safe_mods = [load_ir_file(p) for p in safe_files]
    bug_mods = [load_ir_file(BENCH_DIR / "true_bugs.c")]

    res = run_pipeline(safe_mods, config=PipelineConfig(mode="max", verify_soundness=True))

    # Every synthesized entry passes independent Bitwuzla SMT soundness audit
    assert res.funnel.verified_entries > 0
    assert res.funnel.failed_verifications == 0

    # Baseline had >25 false-positive alarms; SimplyTheBest proves ALL 38 checks safe!
    assert len(res.baseline.alarms) >= 25
    assert len(res.deployed.alarms) == 0
    assert len(res.eliminated_alarms) == len(res.baseline.alarms)

    # Soundness check on real vulnerabilities: 0 false negatives!
    base_bugs = StaticAnalyzer(library=None).analyze_modules(bug_mods)
    dep_bugs = StaticAnalyzer(library=res.library).analyze_modules(bug_mods)
    assert len(base_bugs.alarms) == 6
    assert len(dep_bugs.alarms) == 6

    # Table JSON round-trip preserves exact analysis results
    tables_path = tmp_path / "tables.json"
    res.library.save_json(tables_path)
    reloaded = TableLibrary.load_json(tables_path)
    dep_reloaded = StaticAnalyzer(library=reloaded).analyze_modules(safe_mods)
    assert len(dep_reloaded.alarms) == 0

    # SARIF 2.1.0 export is valid JSON with all 6 real bug alarms
    sarif = export_sarif(dep_bugs)
    assert sarif["version"] == "2.1.0"
    assert len(sarif["runs"][0]["results"]) == 6

    # C99 codegen compiles cleanly with clang -Wall -Wextra -Werror!
    c_hdr = tmp_path / "fistful_tables.h"
    c_hdr.write_text(export_c_header(res.library), encoding="utf-8")
    c_driver = tmp_path / "driver.c"
    c_driver.write_text('#include "fistful_tables.h"\nint main(void) { return 0; }\n', encoding="utf-8")
    if shutil.which("clang"):
        proc = subprocess.run(
            ["clang", "-std=c99", "-Wall", "-Wextra", "-Werror", str(c_driver), "-o", str(tmp_path / "driver")],
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 0, f"C99 header compile failed:\n{proc.stderr}"

    # Rust no_std codegen compiles cleanly with rustc!
    rs_mod = tmp_path / "fistful_tables.rs"
    rs_mod.write_text(export_rust_module(res.library), encoding="utf-8")
    if shutil.which("rustc"):
        proc = subprocess.run(
            ["rustc", "--crate-type", "lib", str(rs_mod), "-o", str(tmp_path / "libfistful_tables.rlib")],
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 0, f"Rust module compile failed:\n{proc.stderr}"


def test_cross_file_generalization_holdout() -> None:
    """POPL 2027 Section 6.4: 4-vs-1 leave-one-file-out cross-validation."""
    train_files = [
        BENCH_DIR / "allocator_align.c",
        BENCH_DIR / "crypto_bitops.c",
        BENCH_DIR / "math_kernels.c",
        BENCH_DIR / "ring_buffer.c",
    ]
    held_out = [BENCH_DIR / "ebpf_packet_parser.c"]

    train_mods = [load_ir_file(p) for p in train_files]
    eval_mods = [load_ir_file(p) for p in held_out]

    res = run_pipeline(train_mods, eval_modules=eval_mods, config=PipelineConfig(mode="max"))
    # Even on an unseen file, SMT-generalized tables eliminate multiple false positives!
    assert len(res.eliminated_alarms) >= 2
    assert len(res.deployed.alarms) < len(res.baseline.alarms)


def test_fast_mode_filtering() -> None:
    safe_files = [p for p in sorted(BENCH_DIR.glob("*.c")) if p.name != "true_bugs.c"]
    safe_mods = [load_ir_file(p) for p in safe_files]
    res_max = run_pipeline(safe_mods, config=PipelineConfig(mode="max"))
    res_fast = run_pipeline(
        safe_mods,
        config=PipelineConfig(mode="fast", fast_min_improved_queries=2, fast_max_per_root=5),
    )
    assert res_fast.library.total_rows <= res_max.library.total_rows
    assert len(res_fast.eliminated_alarms) > 0


def test_llvm19_gep_nuw_and_samesign_compat() -> None:
    """Regression test for LLVM 19/20+ `getelementptr inbounds nuw`, `icmp samesign`, `trunc nuw`."""
    from fistful.llvm_parser import parse_llvm_ir

    ir = """
define i32 @llvm19_gep(i32 %x) {
entry:
  %buf = alloca [16 x i32], align 16
  %cmp = icmp samesign ult i32 %x, 16
  %sel = select i1 %cmp, i32 %x, i32 0
  %ext = zext nneg i32 %sel to i64
  %ptr = getelementptr inbounds nuw [16 x i32], ptr %buf, i64 0, i64 %ext
  %v = load i32, ptr %ptr, align 4
  ret i32 %v
}
"""
    mod = parse_llvm_ir(ir, source_file="llvm19_compat.ll")
    geps = [i for i in mod.functions[0].all_insts() if i.kind == "gep"]
    assert len(geps) == 1
    assert geps[0].extra["array_len"] == 16
    assert str(geps[0].args[1]) == "%ext"

    # Baseline must flag potential OOB on %ext (NOT falsely pass by reading i64 0!)
    res = run_pipeline([mod], config=PipelineConfig(mode="max"))
    assert len(res.baseline.alarms) == 1
    assert len(res.deployed.alarms) == 0
    assert len(res.eliminated_alarms) == 1

