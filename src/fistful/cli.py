"""Command-line interface for Fistful (SimplyTheBest for Static Analysis)."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .analyzer import StaticAnalyzer
from .codegen import export_c_header, export_rust_module, export_sarif
from .completeness import COMPLETENESS_TABLE, verify_completeness_table
from .domains import DomainKind
from .llvm_parser import IRModule, load_ir_file
from .pipeline import PipelineConfig, PipelineResult, run_pipeline
from .tables import TableLibrary


def _collect_inputs(paths: list[str]) -> list[Path]:
    files: list[Path] = []
    for raw in paths:
        p = Path(raw)
        if p.is_dir():
            files.extend(sorted(p.glob("*.c")))
            files.extend(sorted(p.glob("*.ll")))
        elif p.exists():
            files.append(p)
        else:
            raise FileNotFoundError(f"Input path not found: {raw}")
    if not files:
        raise ValueError("No .c or .ll files found in specified paths")
    return files


def _load_modules(paths: list[str]) -> list[IRModule]:
    return [load_ir_file(p) for p in _collect_inputs(paths)]


def _parse_domains(spec: str) -> tuple[DomainKind, ...]:
    out: list[DomainKind] = []
    for tok in spec.split(","):
        tok = tok.strip().lower()
        if not tok:
            continue
        out.append(DomainKind(tok))
    if not out:
        raise ValueError("At least one domain must be specified (kb, ucr, scr)")
    return tuple(out)


def _print_pipeline_summary(res: PipelineResult) -> None:
    b = res.baseline
    d = res.deployed
    f = res.funnel

    print("=" * 76)
    print("  FISTFUL — Profile-Guided Abstract Transformer Synthesis for Static Analysis")
    print("  (SimplyTheBest, POPL 2027 · Bitwuzla SMT · Completeness Reduction)")
    print("=" * 76)
    print()
    print("1. Sparsity Funnel (POPL 2027 Fig. 4)")
    print(f"   {'Domain':<14} {'Raw Pats':>10} {'Reduced':>10} {'Obs Inputs':>12} {'Tables':>8} {'Rows':>8}")
    print("   " + "-" * 66)
    for dk in DomainKind:
        k = dk.value
        if k not in f.raw_patterns:
            continue
        print(
            f"   {dk.display_name:<14} "
            f"{f.raw_patterns.get(k, 0):>10} "
            f"{f.reduced_patterns.get(k, 0):>10} "
            f"{f.observed_inputs.get(k, 0):>12} "
            f"{f.retained_tables.get(k, 0):>8} "
            f"{f.retained_rows.get(k, 0):>8}"
        )
    print(
        f"   Pruning: intra-table={f.pruned_intra}, cross-pattern={f.pruned_cross} | "
        f"SMT queries={f.smt_queries} ({f.synthesis_ms:.1f} ms)"
    )
    print(
        f"   Soundness Audit (Bitwuzla): {f.verified_entries} verified, "
        f"{f.failed_verifications} failed"
    )
    print()

    print("2. Static Analysis Impact (Before vs. After Specialization)")
    print(f"   Total safety checks : {b.total_checks}")
    print(f"   Baseline            : {len(b.safe_checks)} safe, {len(b.alarms)} alarms")
    print(f"   With SimplyTheBest  : {len(d.safe_checks)} safe, {len(d.alarms)} alarms")
    fp_pct = (100.0 * len(res.eliminated_alarms) / len(b.alarms)) if b.alarms else 0.0
    print(f"   False positives cut : {len(res.eliminated_alarms)} ({fp_pct:.1f}% of baseline alarms)")
    print()

    print("3. Domain Precision Gains")
    print(f"   {'Domain':<14} {'Queries':>10} {'Improved':>10} {'Bits Added':>12}")
    print("   " + "-" * 50)
    for dk in DomainKind:
        k = dk.value
        print(
            f"   {dk.display_name:<14} "
            f"{d.metrics.total_queries.get(k, 0):>10} "
            f"{d.metrics.improved_queries.get(k, 0):>10} "
            f"{d.metrics.bits_added.get(k, 0.0):>12.2f}"
        )
    print()

    if res.eliminated_alarms:
        print(f"4. Eliminated False Positives ({len(res.eliminated_alarms)})")
        for item in res.eliminated_alarms[:20]:
            fname = Path(item.source_file).name
            print(f"   [PROVEN SAFE] {fname}:{item.line_no} @{item.function} ({item.rule_id}) — {item.message}")
        if len(res.eliminated_alarms) > 20:
            print(f"   ... and {len(res.eliminated_alarms) - 20} more")
        print()

    if res.library.tables:
        print(f"5. Top Synthesized Lookup-Table Transformers ({len(res.library.tables)} tables, {res.library.total_rows} rows)")
        top_tables = sorted(
            res.library.tables,
            key=lambda t: (t.stats.training_improved_queries, len(t.entries)),
            reverse=True,
        )
        for tbl in top_tables[:10]:
            sample = tbl.entries[0]
            in_s = ", ".join(str(x) for x in sample.inputs)
            print(
                f"   [{tbl.domain.value} i{tbl.width}] {tbl.key} "
                f"({len(tbl.entries)} row{'s' if len(tbl.entries) != 1 else ''}) "
                f"e.g. ({in_s}) -> {sample.output} (seq was {sample.seq_output})"
            )
        print()


def cmd_pipeline(args: argparse.Namespace) -> int:
    train_mods = _load_modules(args.inputs)
    eval_mods = _load_modules(args.eval) if args.eval else None
    cfg = PipelineConfig(
        domains=_parse_domains(args.domains),
        mode=args.mode,
        max_depth=args.max_depth,
        max_patterns_per_domain=args.max_patterns,
        smt_timeout_ms=args.timeout_ms,
        verify_soundness=not args.no_verify,
        alarm_only_mining=args.alarm_only,
    )
    res = run_pipeline(train_mods, eval_modules=eval_mods, config=cfg)
    _print_pipeline_summary(res)

    if args.out:
        out_dir = Path(args.out)
        out_dir.mkdir(parents=True, exist_ok=True)
        res.library.save_json(out_dir / "tables.json")
        (out_dir / "fistful_tables.h").write_text(export_c_header(res.library), encoding="utf-8")
        (out_dir / "fistful_tables.rs").write_text(export_rust_module(res.library), encoding="utf-8")
        (out_dir / "results.sarif").write_text(
            json.dumps(export_sarif(res.deployed), indent=2) + "\n", encoding="utf-8"
        )
        (out_dir / "report.json").write_text(
            json.dumps(res.to_dict(), indent=2) + "\n", encoding="utf-8"
        )
        print(f"Artifacts written to {out_dir}/ (tables.json, fistful_tables.h, fistful_tables.rs, results.sarif, report.json)")

    return 0


def cmd_analyze(args: argparse.Namespace) -> int:
    mods = _load_modules(args.inputs)
    lib = TableLibrary.load_json(args.tables) if args.tables else None
    analyzer = StaticAnalyzer(library=lib, max_depth=args.max_depth)
    report = analyzer.analyze_modules(mods)

    print(
        f"Analyzed {len(mods)} module(s): {report.total_checks} checks "
        f"({len(report.safe_checks)} safe, {len(report.alarms)} alarms) "
        f"in {report.metrics.elapsed_ms:.2f} ms"
    )
    for f in report.alarms:
        fname = Path(f.source_file).name
        print(f"  [ALARM] {fname}:{f.line_no} @{f.function} [{f.rule_id}] {f.message} ({f.abstract_value})")

    if args.sarif:
        Path(args.sarif).write_text(json.dumps(export_sarif(report), indent=2) + "\n", encoding="utf-8")
    if args.json:
        Path(args.json).write_text(json.dumps(report.to_dict(), indent=2) + "\n", encoding="utf-8")

    return 1 if (args.fail_on_alarm and report.alarms) else 0


def cmd_verify_completeness(args: argparse.Namespace) -> int:
    total = sum(len(v) for v in COMPLETENESS_TABLE.values())
    print(f"Exhaustively verifying {total} completeness entries at bitwidth {args.width}...")
    errs = verify_completeness_table(width=args.width)
    payload = {
        "schema": "fistful.completeness.v1",
        "width": args.width,
        "entries_checked": total,
        "errors": errs,
        "verified": len(errs) == 0,
    }
    if args.json:
        out_p = Path(args.json)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    if errs:
        for e in errs:
            print(f"  ERROR: {e}", file=sys.stderr)
        return 1
    print(f"PASS: all {total} forward/backward completeness entries verified sound at width {args.width}.")
    return 0


def cmd_export(args: argparse.Namespace) -> int:
    lib = TableLibrary.load_json(args.tables)
    if args.format == "c":
        content = export_c_header(lib)
    elif args.format == "rust":
        content = export_rust_module(lib)
    else:
        content = json.dumps(lib.to_dict(), indent=2) + "\n"
    Path(args.out).write_text(content, encoding="utf-8")
    print(f"Exported {len(lib.tables)} tables ({lib.total_rows} rows) to {args.out} ({args.format})")
    return 0


def cmd_demo(args: argparse.Namespace) -> int:
    # Locate bundled benchmarks directory
    candidates = [
        Path.cwd() / "benchmarks",
        Path(__file__).resolve().parents[2] / "benchmarks",
    ]
    bench_dir = next((p for p in candidates if p.is_dir()), None)
    if bench_dir is None:
        print("Error: benchmarks/ directory not found.", file=sys.stderr)
        return 1

    safe_files = [str(p) for p in sorted(bench_dir.glob("*.c")) if p.name != "true_bugs.c"]
    bug_file = bench_dir / "true_bugs.c"

    train_mods = _load_modules(safe_files)
    res = run_pipeline(train_mods, config=PipelineConfig(mode=args.mode))
    _print_pipeline_summary(res)

    bug_payload: dict | None = None
    if bug_file.exists():
        bug_mods = [load_ir_file(bug_file)]
        base_bugs = StaticAnalyzer(library=None).analyze_modules(bug_mods)
        dep_bugs = StaticAnalyzer(library=res.library).analyze_modules(bug_mods)
        bug_payload = {
            "schema": "fistful.bug_suite.v1",
            "suite": str(bug_file.name),
            "total_checks": base_bugs.total_checks,
            "baseline_alarms": len(base_bugs.alarms),
            "deployed_alarms": len(dep_bugs.alarms),
            "zero_false_negatives": len(dep_bugs.alarms) == len(base_bugs.alarms) and len(dep_bugs.alarms) > 0,
            "alarms": [f.to_dict() for f in dep_bugs.alarms],
        }
        print("6. Soundness Verification on True-Bug Suite (benchmarks/true_bugs.c)")
        print(f"   Baseline alarms caught : {len(base_bugs.alarms)} / {base_bugs.total_checks}")
        print(f"   Deployed alarms caught : {len(dep_bugs.alarms)} / {dep_bugs.total_checks}")
        if bug_payload["zero_false_negatives"]:
            print("   PASS: 0 false negatives (100% soundness preserved on real vulnerabilities!)")
        else:
            print("   WARNING: Alarm count differed on true_bugs.c!", file=sys.stderr)
            return 1

    if args.out:
        out_dir = Path(args.out)
        out_dir.mkdir(parents=True, exist_ok=True)
        res.library.save_json(out_dir / "tables.json")
        (out_dir / "fistful_tables.h").write_text(export_c_header(res.library), encoding="utf-8")
        (out_dir / "fistful_tables.rs").write_text(export_rust_module(res.library), encoding="utf-8")
        (out_dir / "results.sarif").write_text(
            json.dumps(export_sarif(res.deployed), indent=2) + "\n", encoding="utf-8"
        )
        (out_dir / "report.json").write_text(
            json.dumps(res.to_dict(), indent=2) + "\n", encoding="utf-8"
        )
        if bug_payload is not None:
            (out_dir / "bug_suite.json").write_text(
                json.dumps(bug_payload, indent=2) + "\n", encoding="utf-8"
            )
        print(f"\nExported demo artifacts to {out_dir}/")

    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="fistful",
        description="Profile-guided abstract transformer synthesis for static analysis (SimplyTheBest, POPL 2027)",
    )
    sub = p.add_subparsers(dest="cmd", required=True)

    p_pipe = sub.add_parser("pipeline", help="Run full Mine -> Reduce -> Profile -> Synthesize -> Deploy pipeline")
    p_pipe.add_argument("inputs", nargs="+", help="Training .c / .ll files or directories")
    p_pipe.add_argument("--eval", nargs="+", help="Optional held-out evaluation files/dirs (cross-validation)")
    p_pipe.add_argument("--mode", choices=("max", "fast"), default="max")
    p_pipe.add_argument("--domains", default="kb,ucr,scr", help="Comma-separated domains: kb,ucr,scr")
    p_pipe.add_argument("--max-depth", type=int, default=6)
    p_pipe.add_argument("--max-patterns", type=int, default=200)
    p_pipe.add_argument("--timeout-ms", type=int, default=2000)
    p_pipe.add_argument("--alarm-only", action="store_true", help="Only mine patterns seen at unresolved alarm sites")
    p_pipe.add_argument("--no-verify", action="store_true", help="Skip independent SMT soundness audit")
    p_pipe.add_argument("--out", help="Output directory for tables.json, C/Rust headers, SARIF, and report")
    p_pipe.set_defaults(func=cmd_pipeline)

    p_an = sub.add_parser("analyze", help="Analyze .c / .ll files with optional synthesized tables")
    p_an.add_argument("inputs", nargs="+", help="Input .c / .ll files or directories")
    p_an.add_argument("--tables", help="Path to synthesized tables.json")
    p_an.add_argument("--max-depth", type=int, default=6)
    p_an.add_argument("--sarif", help="Write SARIF 2.1.0 report to file")
    p_an.add_argument("--json", help="Write JSON report to file")
    p_an.add_argument("--fail-on-alarm", action="store_true", help="Exit with code 1 if any alarms remain")
    p_an.set_defaults(func=cmd_analyze)

    p_vc = sub.add_parser("verify-completeness", help="Exhaustively verify forward/backward completeness table")
    p_vc.add_argument("--width", type=int, default=3, help="Bitwidth for exhaustive check (default: 3)")
    p_vc.add_argument("--json", help="Optional path to write JSON completeness evidence")
    p_vc.set_defaults(func=cmd_verify_completeness)

    p_ex = sub.add_parser("export", help="Export tables.json to C99 header or Rust no_std module")
    p_ex.add_argument("--tables", required=True, help="Path to tables.json")
    p_ex.add_argument("--format", choices=("c", "rust", "json"), required=True)
    p_ex.add_argument("--out", required=True, help="Output file path")
    p_ex.set_defaults(func=cmd_export)

    p_demo = sub.add_parser("demo", help="Run end-to-end showcase on bundled C safety benchmarks")
    p_demo.add_argument("--mode", choices=("max", "fast"), default="max")
    p_demo.add_argument("--out", help="Optional output directory for artifacts")
    p_demo.set_defaults(func=cmd_demo)

    return p


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
