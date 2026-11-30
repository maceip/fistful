# Fistful

<img width="640" height="357" alt="image_20261130023302 Medium" src="https://github.com/user-attachments/assets/87c3c43e-d377-42e4-8238-fe42d69f8f6f" />


**Profile-guided abstract transformer synthesis for static analysis** — implementing the **SimplyTheBest** methodology from:

> Dominic Kennedy, Xuanyu Peng, Yuyou Fan, John Regehr, Loris D'Antoni, and Ben Greenman.
> **A Fistful of Abstract Values: Crafting the Transformers Compilers Actually Need.**
> *Proceedings of the ACM on Programming Languages (POPL 2027)*, Vol. 11, Article 32.
> [Paper PDF](https://users.cs.utah.edu/~blg/publications/xsynth/kpfrdg-popl-2027.pdf) · [DOI: 10.1145/3871734](https://doi.org/10.1145/3871734)

---

## Why SimplyTheBest for Static Analysis?

Lightweight static analyzers — eBPF verifiers (`tnum` + ranges), C/LLVM IR bounds/alignment checkers, and Astrée-style abstract interpreters — rely on fast non-relational integer domains (`KnownBits`, `UConstRange`, `SConstRange`). Evaluating instructions one-by-one (**sequential composition**) loses precision across multi-instruction idioms and repeated SSA variables such as:

- `x - (x % 8)` / `x - (x & 7)` / `x ^ (x & 7)` (alignment invariants)
- `x & (x - 1)` (parity / 2-byte alignment)
- `(offset < 64) ? offset : 0` (clamped buffer indices & non-negativity)
- `(mtu == 0) ? 1 : mtu` (non-zero divisor guards)
- `(shift < 32) ? shift : 0` (shift-UB guards)
- `(x - 1) / x` (quotient identities)

In static analysis, every precision gap becomes a **false-positive alarm**. Writing composite abstract transformers by hand is ad-hoc and error-prone — and an unsound transformer introduces **false negatives** (missed vulnerabilities / verifier bypasses).

**Fistful** closes these precision gaps automatically using the paper's key empirical discovery: **real analyses exercise only a tiny fraction ("a fistful") of their abstract domains on any given instruction pattern.** Instead of synthesizing closed-form formulas over the full abstract domain, Fistful mines recurring SSA DAG patterns from real code, reduces them with completeness theory, profiles the exact abstract inputs observed in practice, computes maximally precise outputs offline with **Bitwuzla SMT**, compresses the resulting lookup tables with subsumption pruning, verifies every single table row independently via SMT, and deploys them inside a static analyzer (or exports them to zero-dependency **C99** / **Rust `no_std`** tables).

---

## Architecture & Mapping to POPL 2027

```
  C / LLVM IR Corpus (.c via clang, or .ll)
           │
           ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │ 1. Pattern Mining (Section 4.1)                                     │
  │    Backward SSA DAG slicing at analysis queries & alarm sites,      │
  │    preserving SSA value reuse across shared operands                │
  └───────────────────────────────┬─────────────────────────────────────┘
                                  ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │ 2. Completeness Reduction & Canonicalization (Section 4.2)          │
  │    • Forward/backward completeness cuts (Def 4.1, Cor 4.2, Def 4.3) │
  │    • Never cuts across reused SSA values                            │
  │    • Commutative sorting, ICmp predicate flips, alpha-renaming      │
  └───────────────────────────────┬─────────────────────────────────────┘
                                  ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │ 3. Input Profiling + Bitwuzla SMT Synthesis (Sections 3.3 & 4.3)    │
  │    • Profile observed abstract input tuples S_pat                   │
  │    • Quantifier-free SMT synthesis of f#_best(A) vs pat#_seq(A)     │
  │    • SMT-verified input generalization (lattice widening)           │
  │    • Intra-table (Def 3.6, Thm 3.7) & cross-pattern (Def 3.12)      │
  │      subsumption pruning + independent Bitwuzla soundness audit     │
  └───────────────────────────────┬─────────────────────────────────────┘
                                  ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │ 4. Static Analysis Deployment & Codegen (Def 3.4, Def 3.11, Fig 3)  │
  │    • Shared-root dispatch + effective depth budgeting               │
  │    • ReducedProduct (KnownBits × UConstRange × SConstRange)         │
  │    • 6 safety checkers: buffer-oob, div-by-zero, shift-ub,          │
  │      alignment, integer-overflow, signed-nonneg / assert-violation  │
  │    • Exports: SARIF 2.1.0, JSON, C99 header, Rust no_std module     │
  └─────────────────────────────────────────────────────────────────────┘
```

### Static-Analysis-Specific Extensions

1. **Reduced Product (`KnownBits × UConstRange × SConstRange`)**: Mutually tightens bit-level facts and signed/unsigned intervals to fixpoint so safety obligations (e.g., alignment + bounds) benefit from all three domains simultaneously.
2. **Alarm-Site Prioritization**: Optional `--alarm-only` mining targets only patterns occurring at unresolved false-positive alarm sites.
3. **SMT-Verified Input Generalization**: Widens concrete constants in table preconditions (e.g., `y = 8` → `??...??000` for any multiple of 8; fallback `16` → `[1, UINT32_MAX]` for any non-zero value) when Bitwuzla proves the wider precondition sound — shrinking tables and improving cross-project generalization (addressing Section 6.4's project-split gap).
4. **Zero-Dependency Production Table Export**: Emits `-Wall -Wextra -Werror`-clean C99 (`fistful_tables.h`) and `no_std` Rust (`fistful_tables.rs`) lookup tables ready to embed into external analyzers or eBPF verifiers, plus **SARIF 2.1.0** diagnostics.

---

## Verified Benchmark Results (`fistful demo`)

Running `fistful demo` on the bundled C safety suite (`allocator_align.c`, `ebpf_packet_parser.c`, `ring_buffer.c`, `crypto_bitops.c`, `math_kernels.c`) plus the real-vulnerability negative suite (`true_bugs.c`):

| Metric | Baseline (Per-Instruction) | With Fistful (SimplyTheBest) |
|---|---:|---:|
| Safety checks evaluated (safe suite) | 38 | 38 |
| Checks proven safe | 6 | **38** |
| False-positive alarms | 32 | **0 (100% eliminated)** |
| Real bugs caught on `true_bugs.c` | 6 / 6 | **6 / 6 (0 false negatives)** |
| Synthesized tables / rows (KB + UCR + SCR) | — | **36 tables, 63 rows** |
| Pruning (intra-table / cross-pattern) | — | **5 intra / 9 cross** |
| Independent Bitwuzla SMT soundness audit | — | **63 / 63 verified, 0 failed** |
| Precision bits added (`KB` / `UCR` / `SCR`) | — | **+442.0 / +413.2 / +469.2 bits** |

Example synthesized & SMT-generalized rules discovered automatically from raw C code:

- `[kb i32] sub(x0, urem(x0, x1))`: `(Top, ??...??000) -> ??...??000` *(any multiple of 8 preserves 3 trailing zero bits — POPL 2027 Section 2)*
- `[kb i32] and(x0, sub(x0, x1))`: `(Top, 1) -> ??...??0` *(LSB always 0 — POPL 2027 Section 1.1)*
- `[ucr i32] select(icmp_eq(x0, x1), x2, x0)`: `(Top, [0, 0], [1, UINT32_MAX]) -> [1, UINT32_MAX]` *(any non-zero fallback proves divisor non-zero)*
- `[ucr i32] select(icmp_ult(x0, x1), x0, x2)`: `(Top, [0, 256], [0, 255]) -> [0, 255]` *(clamped buffer index)*

---

## Installation & Quickstart

Requires Python 3.11+ and `clang` (for compiling `.c` files to LLVM IR; `.ll` files work without `clang`).

```bash
pip install -e ".[dev]"
```

### 1. Run the End-to-End Demo

```bash
fistful demo --out out/
```

This mines patterns, synthesizes and SMT-verifies lookup tables, reports false positives eliminated, checks 0 false negatives on `benchmarks/true_bugs.c`, and exports `out/tables.json`, `out/fistful_tables.h`, `out/fistful_tables.rs`, and `out/results.sarif`.

### 2. Run the Pipeline on Your Own C / LLVM IR Codebase

```bash
# Train and evaluate on a directory of .c or .ll files (MAX or FAST mode)
fistful pipeline path/to/src/ --mode max --out out/

# Cross-validation: synthesize on train_dir/, evaluate generalization on held_out/
fistful pipeline train_dir/ --eval held_out/ --out out/

# Analyze with pre-synthesized tables and emit SARIF 2.1.0
fistful analyze path/to/file.c --tables out/tables.json --sarif results.sarif --fail-on-alarm
```

### 3. Verify the Completeness Table Exhaustively

```bash
fistful verify-completeness --width 3
```

### 4. Export Tables to C99 or Rust `no_std`

```bash
fistful export --tables out/tables.json --format c --out fistful_tables.h
fistful export --tables out/tables.json --format rust --out fistful_tables.rs
```

### 5. Run the Full Test & Soundness Fuzz Suite

```bash
pytest
```

The test suite verifies:
- Lattice laws & exhaustive 4-bit `ReducedProduct` soundness (`tests/test_domains.py`)
- All three POPL 2027 Section 4.2.1 pattern-reduction examples + exhaustive 3-bit completeness table verification (`tests/test_completeness.py`)
- POPL 2027 headline patterns (`x -nsw (x % y)`, `x & (x - 1)`, ClamAV `select`, CMake `udiv(x - 1, x)`), intra-table pruning, and cross-pattern pruning (`tests/test_smt_synthesis.py`)
- Randomized soundness fuzzing of all built-in per-instruction transformers and brute-force exactness verification of Bitwuzla synthesis (`tests/test_soundness_fuzz.py`)
- End-to-end false-positive elimination, 0 false negatives on `true_bugs.c`, leave-one-file-out holdout generalization, `clang -std=c99 -Wall -Wextra -Werror` compilation of exported C99 headers, and `rustc --crate-type lib` compilation of exported Rust modules (`tests/test_pipeline_e2e.py`)

### 6. CI-Based Static Analysis Proof Gate (`@gdp-ts/core`)

`proof-gate/` implements a compile-time + lint-time + CI proof-carrying release gate using [`@gdp-ts/core`](https://github.com/rauchg/gdp-ts) (*Ghosts of Departed Proofs* for TypeScript).

No synthesized lookup-table bundle can obtain a release certificate (`emitVerifiedReleaseCertificate`) unless all four independent proofs are minted about the **exact same named artifacts** via `name(...)`:

- `SmtSoundnessVerified<T>` (`proof-gate/src/proofs/smt-soundness.ts`) — every row in `tables.json` passed independent Bitwuzla SMT soundness verification.
- `CompletenessVerified<C>` (`proof-gate/src/proofs/completeness.ts`) — exhaustive completeness table verification passed with zero counterexamples.
- `ZeroFalsePositives<T, R>` (`proof-gate/src/proofs/false-positive-free.ts`) — deployed tables `T` eliminated false positives on the safe suite (`alarms === 0`) and match `R`'s audited summary.
- `ZeroFalseNegatives<T, B>` (`proof-gate/src/proofs/zero-false-negatives.ts`) — deployed tables `T` preserved 100% soundness on `benchmarks/true_bugs.c`.

```bash
# Produce static analysis evidence bundle
fistful demo --out out/
fistful verify-completeness --width 3 --json out/completeness.json

# Run @gdp-ts/core typecheck (including @ts-expect-error negative proof tests in mistakes.ts),
# ESLint strict preset (@gdp-ts/core/lint/eslint), unit tests, and live CI certificate minting:
cd proof-gate
npm ci
npm run check
npm run verify -- ../out
```

---

## Module Layout

| Module | Role |
|---|---|
| `src/fistful/domains.py` | `KnownBits`, `UConstRange`, `SConstRange`, and sound `ReducedProduct` |
| `src/fistful/ir.py` | Acyclic SSA `Pattern` DAG, 50+ flagged LLVM `Op`s, canonicalization, pattern matching (`pat1 ⪯ pat2`), concrete semantics |
| `src/fistful/completeness.py` | Forward/backward completeness table, exhaustive verifier, pattern reduction (Def 4.1–4.3) |
| `src/fistful/smt.py` | Bitwuzla bitvector semantics encoder, model-guided quantifier-free best transformer synthesis, soundness auditor |
| `src/fistful/tables.py` | `LookupTableTransformer`, SMT-verified input generalization, intra/cross-pattern subsumption pruning, MAX/FAST modes |
| `src/fistful/base_transformers.py` | Sound built-in per-instruction baseline transformers |
| `src/fistful/llvm_parser.py` | LLVM 18–21 IR parser, Clang C frontend, scalar `mem2reg` SSA promotion, pure diamond ternary-to-`select` lifting |
| `src/fistful/analyzer.py` | Demand-driven analyzer, CFG branch refinement, mining/profiling/deployment hooks, 6 safety checkers |
| `src/fistful/pipeline.py` | End-to-end SimplyTheBest orchestration & before/after metrics |
| `src/fistful/codegen.py` | C99 header, Rust `no_std` module, and SARIF 2.1.0 exporters |
| `src/fistful/cli.py` | `fistful` CLI (`demo`, `pipeline`, `analyze`, `verify-completeness`, `export`) |
| `proof-gate/` | `@gdp-ts/core` CI proof gate (`proofs/`, `policies/`, `gate/`, `mistakes.ts`, strict ESLint preset) |

---

## Citation

If you use this work, please cite the original POPL 2027 paper:

```bibtex
@article{kennedy2027fistful,
  author  = {Kennedy, Dominic and Peng, Xuanyu and Fan, Yuyou and Regehr, John and D'Antoni, Loris and Greenman, Ben},
  title   = {A Fistful of Abstract Values: Crafting the Transformers Compilers Actually Need},
  journal = {Proceedings of the ACM on Programming Languages},
  volume  = {11},
  number  = {POPL},
  articleno = {32},
  year    = {2027},
  doi     = {10.1145/3871734}
}
```

## License

MIT — see [LICENSE](LICENSE).
