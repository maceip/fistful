"""Lookup-table abstract transformers, subsumption pruning, and pattern libraries.

Implements:
  - Definition 3.4 (Lookup-table transformer semantics: base ⊓ ∏ covering outputs)
  - Definition 3.6 & Theorem 3.7 (Intra-table subsumption pruning)
  - Definition 3.12 (Cross-pattern subsumption pruning across pat_a ⪯ pat)
  - Section 5 (MAX mode and FAST mode deployment configurations)
"""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable

from .domains import (
    DomainKind,
    DomainVal,
    KnownBits,
    SConstRange,
    UConstRange,
    domain_from_dict,
    domain_top,
)
from .ir import (
    NodeType,
    Op,
    Pattern,
    extract_subpattern,
    match_pattern,
)
from .smt import SMTSynthesizer


@dataclass(frozen=True)
class TableEntry:
    """Single synthesized entry <A -> O> in a lookup-table transformer."""

    inputs: tuple[DomainVal, ...]
    output: DomainVal
    seq_output: DomainVal | None = None
    hit_count: int = 0
    smt_verified: bool = False

    def covers(self, query: tuple[DomainVal, ...]) -> bool:
        """True iff query ⊑ self.inputs pointwise (Definition 3.4)."""
        if len(query) != len(self.inputs):
            return False
        return all(q.leq(a) for q, a in zip(query, self.inputs))

    def to_dict(self) -> dict[str, Any]:
        return {
            "inputs": [a.to_dict() for a in self.inputs],
            "output": self.output.to_dict(),
            "seq_output": self.seq_output.to_dict() if self.seq_output is not None else None,
            "hit_count": self.hit_count,
            "smt_verified": self.smt_verified,
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> TableEntry:
        return cls(
            inputs=tuple(domain_from_dict(x) for x in d["inputs"]),
            output=domain_from_dict(d["output"]),
            seq_output=domain_from_dict(d["seq_output"]) if d.get("seq_output") else None,
            hit_count=int(d.get("hit_count", 0)),
            smt_verified=bool(d.get("smt_verified", False)),
        )


@dataclass
class TableBuildStats:
    observed_inputs: int = 0
    dropped_top: int = 0
    dropped_bottom: int = 0
    dropped_timeout: int = 0
    dropped_seq_equal: int = 0
    pruned_intra: int = 0
    pruned_cross: int = 0
    smt_queries: int = 0
    training_improved_queries: int = 0

    def to_dict(self) -> dict[str, int]:
        return {
            "observed_inputs": self.observed_inputs,
            "dropped_top": self.dropped_top,
            "dropped_bottom": self.dropped_bottom,
            "dropped_timeout": self.dropped_timeout,
            "dropped_seq_equal": self.dropped_seq_equal,
            "pruned_intra": self.pruned_intra,
            "pruned_cross": self.pruned_cross,
            "smt_queries": self.smt_queries,
            "training_improved_queries": self.training_improved_queries,
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> TableBuildStats:
        return cls(**{k: int(v) for k, v in d.items() if k in cls.__dataclass_fields__})


@dataclass
class LookupTableTransformer:
    """Lookup-table transformer L = (f#, T) for a single canonical Pattern."""

    pattern: Pattern
    domain: DomainKind
    width: int
    entries: list[TableEntry] = field(default_factory=list)
    stats: TableBuildStats = field(default_factory=TableBuildStats)

    @property
    def out_width(self) -> int:
        return 1 if self.pattern.root_type is NodeType.BOOL else self.width

    @property
    def root_op(self) -> Op | None:
        rn = self.pattern.root_node
        return rn.op if rn is not None else None

    @property
    def key(self) -> str:
        return self.pattern.format_expr()

    def lookup(self, query: tuple[DomainVal, ...]) -> DomainVal:
        """Compute ∏ { O | <A -> O> ∈ T and query ⊑ A } (returns Top if none match)."""
        acc = domain_top(self.domain, self.out_width)
        for entry in self.entries:
            if entry.covers(query):
                acc = acc.meet(entry.output)
        return acc

    def apply(
        self,
        query: tuple[DomainVal, ...],
        base_fn: Callable[[tuple[DomainVal, ...]], DomainVal],
    ) -> DomainVal:
        """Definition 3.4: ⟦(f#, T)⟧(Q) = f#(Q) ⊓ ∏ { O | <A -> O> ∈ T and Q ⊑ A }."""
        return base_fn(query).meet(self.lookup(query))

    def to_dict(self) -> dict[str, Any]:
        return {
            "pattern": self.pattern.to_dict(),
            "domain": self.domain.value,
            "width": self.width,
            "entries": [e.to_dict() for e in self.entries],
            "stats": self.stats.to_dict(),
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> LookupTableTransformer:
        return cls(
            pattern=Pattern.from_dict(d["pattern"]),
            domain=DomainKind(d["domain"]),
            width=int(d["width"]),
            entries=[TableEntry.from_dict(e) for e in d["entries"]],
            stats=TableBuildStats.from_dict(d.get("stats", {})),
        )


def _entry_specificity(entry: TableEntry) -> float:
    """Higher value = more specific input (checked first for removal during greedy pruning)."""
    return sum(a.precision_bits() for a in entry.inputs)


def prune_intra_table(
    table: LookupTableTransformer,
    base_eval: Callable[[tuple[DomainVal, ...]], DomainVal] | None = None,
) -> int:
    """Intra-table subsumption pruning (Definition 3.6 & Theorem 3.7).

    Removes entry e = <A -> O> whenever ⟦(f#, T \\ {e})⟧(A) ⊑ O.
    Entries are considered from most-specific to most-general so general covering
    entries (like y = ??00) are preserved over specific ones (like y = 1100).
    """
    if not table.entries:
        return 0

    # Sort indices from most-specific input to most-general input
    order = sorted(range(len(table.entries)), key=lambda i: _entry_specificity(table.entries[i]), reverse=True)
    alive = [True] * len(table.entries)
    removed = 0

    for idx in order:
        cand = table.entries[idx]
        acc = base_eval(cand.inputs) if base_eval is not None else (
            cand.seq_output if cand.seq_output is not None else domain_top(table.domain, table.out_width)
        )
        for j, other in enumerate(table.entries):
            if j == idx or not alive[j]:
                continue
            if other.covers(cand.inputs):
                acc = acc.meet(other.output)
        if acc.leq(cand.output):
            alive[idx] = False
            removed += 1

    table.entries = [e for e, keep in zip(table.entries, alive) if keep]
    table.stats.pruned_intra += removed
    return removed


def prune_cross_pattern(
    tables: list[LookupTableTransformer],
    synth: SMTSynthesizer,
) -> int:
    """Cross-pattern subsumption pruning (Definition 3.12).

    For any pair of tables (T_a, T_pat) in the same domain and width where
    pat_a ⪯ pat via substitution θ, an entry <A -> O> ∈ T_pat is removed if
    pat_a#(θ#(A)) ⊑ O.
    """
    total_removed = 0
    # Group by (domain, width)
    groups: dict[tuple[DomainKind, int], list[LookupTableTransformer]] = {}
    for t in tables:
        if t.entries:
            groups.setdefault((t.domain, t.width), []).append(t)

    for (domain, width), group in groups.items():
        # Order smaller (more general) patterns first
        group_sorted = sorted(group, key=lambda t: t.pattern.num_instructions)
        for target_tbl in group_sorted:
            if not target_tbl.entries:
                continue
            # Find all strictly smaller subpatterns pat_a ⪯ target_tbl.pattern
            sub_matches: list[tuple[LookupTableTransformer, dict[str, str]]] = []
            for sub_tbl in group_sorted:
                if sub_tbl is target_tbl:
                    continue
                if sub_tbl.pattern.num_instructions >= target_tbl.pattern.num_instructions:
                    continue
                if sub_tbl.root_op != target_tbl.root_op:
                    continue
                subst = match_pattern(sub_tbl.pattern, target_tbl.pattern)
                if subst is not None:
                    sub_matches.append((sub_tbl, subst))

            if not sub_matches:
                continue

            kept: list[TableEntry] = []
            for entry in target_tbl.entries:
                # Map target pattern input names to entry's abstract input values
                env_inputs = {
                    inp.name: aval for inp, aval in zip(target_tbl.pattern.inputs, entry.inputs)
                }
                subsumed = False
                for sub_tbl, subst in sub_matches:
                    # Push entry's input through θ# (sequential best transformer of each subterm)
                    induced: list[DomainVal] = []
                    for sub_inp in sub_tbl.pattern.inputs:
                        t_ref = subst[sub_inp.name]
                        if t_ref in env_inputs:
                            induced.append(env_inputs[t_ref])
                        else:
                            sub_pat = extract_subpattern(target_tbl.pattern, t_ref)
                            sub_in_vals = tuple(env_inputs[i.name] for i in sub_pat.inputs)
                            induced.append(
                                synth.eval_sequential_best(sub_pat, domain, width, sub_in_vals)
                            )
                    induced_t = tuple(induced)
                    sub_seq = synth.eval_sequential_best(sub_tbl.pattern, domain, width, induced_t)
                    sub_out = sub_seq.meet(sub_tbl.lookup(induced_t))
                    if sub_out.leq(entry.output):
                        subsumed = True
                        break
                if subsumed:
                    target_tbl.stats.pruned_cross += 1
                    total_removed += 1
                else:
                    kept.append(entry)
            target_tbl.entries = kept

    return total_removed


def _generalize_candidates(aval: DomainVal) -> list[DomainVal]:
    """Generate progressively more general abstract values A' ⊒ aval to test via SMT."""
    w = aval.width
    cands: list[DomainVal] = []

    if isinstance(aval, KnownBits):
        if aval.is_top or aval.is_bottom:
            return []
        cands.append(KnownBits.top(w))
        tz = aval.count_trailing_zeros()
        if tz > 0:
            tz_val = KnownBits(w, (1 << tz) - 1, 0)
            if tz_val != aval and aval.leq(tz_val):
                cands.append(tz_val)
        lz = aval.count_leading_zeros()
        if lz > 0:
            m = (1 << w) - 1
            lz_mask = m ^ ((1 << (w - lz)) - 1) if lz < w else m
            lz_val = KnownBits(w, lz_mask, 0)
            if lz_val != aval and aval.leq(lz_val):
                cands.append(lz_val)
        return cands

    if isinstance(aval, UConstRange):
        if aval.is_top or aval.is_bottom:
            return []
        m = (1 << w) - 1
        cands.append(UConstRange.top(w))
        if aval.lo >= 1:
            cands.append(UConstRange(w, 1, m))
        if aval.lo > 0:
            cands.append(UConstRange(w, 0, aval.hi))
        if aval.hi < m:
            cands.append(UConstRange(w, aval.lo, m))
        return [c for c in cands if c != aval and aval.leq(c)]

    if isinstance(aval, SConstRange):
        if aval.is_top or aval.is_bottom:
            return []
        smin = -(1 << (w - 1))
        smax = (1 << (w - 1)) - 1
        cands.append(SConstRange.top(w))
        if aval.lo >= 1:
            cands.append(SConstRange(w, 1, smax))
        if aval.lo >= 0:
            cands.append(SConstRange(w, 0, smax))
            if aval.lo > 0:
                cands.append(SConstRange(w, 0, aval.hi))
        if aval.lo > smin:
            cands.append(SConstRange(w, smin, aval.hi))
        if aval.hi < smax:
            cands.append(SConstRange(w, aval.lo, smax))
        return [c for c in cands if c != aval and aval.leq(c)]

    return []


def generalize_entry_inputs(
    pattern: Pattern,
    width: int,
    inputs: tuple[DomainVal, ...],
    output: DomainVal,
    synth: SMTSynthesizer,
) -> tuple[DomainVal, ...]:
    """SMT-verified input generalization: widen each input A_i -> A'_i while preserving
    soundness ∀c ∈ γ(A'). defined(c) => pat(c) ∈ γ(output).

    Improves cross-project generalization (POPL 2027 Section 6.4) and increases
    intra-table subsumption while guaranteeing 100% soundness via Bitwuzla.
    """
    cur = list(inputs)
    for idx in range(len(cur)):
        for cand in _generalize_candidates(cur[idx]):
            trial = tuple(cand if i == idx else cur[i] for i in range(len(cur)))
            if synth.verify_entry_sound(pattern, width, trial, output):
                cur[idx] = cand
                break
    return tuple(cur)


def synthesize_pattern_table(
    pattern: Pattern,
    domain: DomainKind,
    width: int,
    observed_inputs: dict[tuple[DomainVal, ...], int],
    synth: SMTSynthesizer,
    keep_bottom: bool = False,
    verify_soundness: bool = True,
    generalize_inputs: bool = False,
) -> LookupTableTransformer:
    """Synthesize and intra-prune a lookup-table transformer for `pattern` on profiled inputs S."""
    stats = TableBuildStats(observed_inputs=len(observed_inputs))
    entries: list[TableEntry] = []

    for inp_tuple, freq in observed_inputs.items():
        res = synth.synthesize_best(pattern, domain, width, inp_tuple)
        stats.smt_queries += res.smt_queries
        if res.timed_out:
            stats.dropped_timeout += 1
            continue
        best_out = res.output
        if best_out.is_top:
            stats.dropped_top += 1
            continue
        if best_out.is_bottom and not keep_bottom:
            stats.dropped_bottom += 1
            continue

        seq_out = synth.eval_sequential_best(pattern, domain, width, inp_tuple)
        # Equation (5): discard entries where sequential transformer is already as precise
        if seq_out.leq(best_out):
            stats.dropped_seq_equal += 1
            continue

        final_inputs = inp_tuple
        if generalize_inputs:
            final_inputs = generalize_entry_inputs(pattern, width, inp_tuple, best_out, synth)

        verified = False
        if verify_soundness:
            verified = synth.verify_entry_sound(pattern, width, final_inputs, best_out)
            if not verified:
                raise RuntimeError(
                    f"SOUNDNESS BUG detected by SMT auditor on {pattern.format_expr()} "
                    f"for inputs {final_inputs} -> {best_out}"
                )

        stats.training_improved_queries += freq
        entries.append(
            TableEntry(
                inputs=final_inputs,
                output=best_out,
                seq_output=seq_out,
                hit_count=freq,
                smt_verified=verified,
            )
        )

    table = LookupTableTransformer(
        pattern=pattern,
        domain=domain,
        width=width,
        entries=entries,
        stats=stats,
    )
    prune_intra_table(table)
    return table


class TableLibrary:
    """Indexed collection of synthesized LookupTableTransformers (shared-root dispatch)."""

    def __init__(self, tables: list[LookupTableTransformer] | None = None) -> None:
        self.tables: list[LookupTableTransformer] = []
        self._index: dict[tuple[DomainKind, int, Op], list[LookupTableTransformer]] = {}
        if tables:
            for t in tables:
                self.add(t)

    def add(self, table: LookupTableTransformer) -> None:
        if not table.entries:
            return
        self.tables.append(table)
        rop = table.root_op
        if rop is not None:
            self._index.setdefault((table.domain, table.width, rop), []).append(table)

    def candidates(self, domain: DomainKind, width: int, root_op: Op) -> list[LookupTableTransformer]:
        return self._index.get((domain, width, root_op), [])

    @property
    def total_rows(self) -> int:
        return sum(len(t.entries) for t in self.tables)

    def filter_fast_mode(
        self,
        min_improved_queries: int = 100,
        max_per_root: int = 25,
    ) -> TableLibrary:
        """Section 5 FAST mode: keep high-impact tables and cap patterns per root op."""
        by_root: dict[tuple[DomainKind, int, Op | None], list[LookupTableTransformer]] = {}
        for t in self.tables:
            if t.stats.training_improved_queries < min_improved_queries:
                continue
            by_root.setdefault((t.domain, t.width, t.root_op), []).append(t)

        selected: list[LookupTableTransformer] = []
        for group in by_root.values():
            group.sort(key=lambda t: t.stats.training_improved_queries, reverse=True)
            selected.extend(group[:max_per_root])
        return TableLibrary(selected)

    def verify_all_sound(self, synth: SMTSynthesizer) -> tuple[int, int]:
        """Independently verify every entry in the library via Bitwuzla SMT.

        Returns (verified_count, failed_count).
        """
        verified = 0
        failed = 0
        for tbl in self.tables:
            for e in tbl.entries:
                if synth.verify_entry_sound(tbl.pattern, tbl.width, e.inputs, e.output):
                    verified += 1
                else:
                    failed += 1
        return verified, failed

    def summary(self) -> dict[str, Any]:
        by_domain: dict[str, dict[str, int]] = {}
        for dk in DomainKind:
            dom_tables = [t for t in self.tables if t.domain is dk]
            by_domain[dk.value] = {
                "tables": len(dom_tables),
                "rows": sum(len(t.entries) for t in dom_tables),
                "max_rows": max((len(t.entries) for t in dom_tables), default=0),
            }
        return {
            "total_tables": len(self.tables),
            "total_rows": self.total_rows,
            "by_domain": by_domain,
        }

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema": "fistful.tables.v1",
            "summary": self.summary(),
            "tables": [t.to_dict() for t in self.tables],
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> TableLibrary:
        return cls([LookupTableTransformer.from_dict(t) for t in d.get("tables", [])])

    def save_json(self, path: str | Path) -> None:
        Path(path).write_text(json.dumps(self.to_dict(), indent=2) + "\n", encoding="utf-8")

    @classmethod
    def load_json(cls, path: str | Path) -> TableLibrary:
        return cls.from_dict(json.loads(Path(path).read_text(encoding="utf-8")))
