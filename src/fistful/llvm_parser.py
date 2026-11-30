"""Real LLVM IR (.ll) parser and Clang C-to-LLVM-IR frontend with SSA promotion.

Parses LLVM 18+ textual IR emitted by `clang -S -emit-llvm` (or hand-written .ll
files), promotes scalar stack allocas to SSA values (mem2reg), lifts pure diamond
ternary CFGs to `select` instructions, and preserves buffer allocation sizes for
static bounds checking.
"""

from __future__ import annotations

import re
import shutil
import subprocess
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .ir import Op


@dataclass(frozen=True)
class ConstInt:
    width: int
    value: int  # stored as raw int (may be negative from IR, masked by width when used)

    def __str__(self) -> str:
        return f"i{self.width} {self.value}"


@dataclass(frozen=True)
class SSARef:
    name: str
    width: int

    def __str__(self) -> str:
        return self.name


IRValue = ConstInt | SSARef


@dataclass
class IRInst:
    result: str | None
    kind: str  # op | cast_width | alloca | gep | load | store | phi | call | br | ret | other
    width: int = 0
    op: Op | None = None
    args: tuple[IRValue, ...] = ()
    extra: dict[str, Any] = field(default_factory=dict)
    line_no: int = 0
    raw: str = ""


@dataclass
class IRBlock:
    label: str
    insts: list[IRInst] = field(default_factory=list)
    preds: list[str] = field(default_factory=list)
    succs: list[str] = field(default_factory=list)


@dataclass
class IRFunction:
    name: str
    params: list[tuple[str, int]]  # (ssa_name, bitwidth; 0 if ptr/non-int)
    blocks: list[IRBlock]
    source_file: str = "<memory>"

    def all_insts(self) -> list[IRInst]:
        out: list[IRInst] = []
        for bb in self.blocks:
            out.extend(bb.insts)
        return out

    def def_map(self) -> dict[str, IRInst]:
        return {inst.result: inst for bb in self.blocks for inst in bb.insts if inst.result}


@dataclass
class IRModule:
    functions: list[IRFunction]
    source_file: str = "<memory>"


_INT_TY_RE = re.compile(r"^i(\d+)$")
_DEFINE_RE = re.compile(r"define\s+.*?@([\w.\-$]+)\s*\(([^)]*)\)")
_LABEL_RE = re.compile(r"^([\w.\-$]+):")


def _parse_int_width(ty: str) -> int:
    m = _INT_TY_RE.match(ty.strip())
    return int(m.group(1)) if m else 0


def _strip_metadata_and_comments(line: str) -> str:
    # Remove trailing '; comment'
    if ";" in line:
        line = line.split(";", 1)[0]
    # Remove trailing ', !tbaa !5' / ', !dbg !10' metadata annotations
    line = re.sub(r",\s*![\w.]+\s+![\w.{}\"]+", "", line)
    return line.strip()


def _parse_operand(tok: str, width: int) -> IRValue:
    tok = tok.strip()
    if tok.startswith("%"):
        return SSARef(tok, width)
    if tok == "true":
        return ConstInt(1, 1)
    if tok == "false":
        return ConstInt(1, 0)
    if tok in ("undef", "poison", "null", "zeroinitializer"):
        return ConstInt(width if width > 0 else 64, 0)
    try:
        return ConstInt(width if width > 0 else 64, int(tok, 0))
    except ValueError:
        return SSARef(tok, width)


def _binop_to_op(mnemonic: str, flags: set[str]) -> Op | None:
    nsw = "nsw" in flags
    nuw = "nuw" in flags
    exact = "exact" in flags
    disjoint = "disjoint" in flags

    if mnemonic == "add":
        if nsw and nuw:
            return Op.ADD_NSW_NUW
        if nsw:
            return Op.ADD_NSW
        if nuw:
            return Op.ADD_NUW
        return Op.ADD
    if mnemonic == "sub":
        if nsw and nuw:
            return Op.SUB_NSW_NUW
        if nsw:
            return Op.SUB_NSW
        if nuw:
            return Op.SUB_NUW
        return Op.SUB
    if mnemonic == "mul":
        if nsw and nuw:
            return Op.MUL_NSW_NUW
        if nsw:
            return Op.MUL_NSW
        if nuw:
            return Op.MUL_NUW
        return Op.MUL
    if mnemonic == "udiv":
        return Op.UDIV_EXACT if exact else Op.UDIV
    if mnemonic == "sdiv":
        return Op.SDIV_EXACT if exact else Op.SDIV
    if mnemonic == "urem":
        return Op.UREM
    if mnemonic == "srem":
        return Op.SREM
    if mnemonic == "and":
        return Op.AND
    if mnemonic == "or":
        return Op.OR_DISJOINT if disjoint else Op.OR
    if mnemonic == "xor":
        return Op.XOR
    if mnemonic == "shl":
        if nsw and nuw:
            return Op.SHL_NSW_NUW
        if nsw:
            return Op.SHL_NSW
        if nuw:
            return Op.SHL_NUW
        return Op.SHL
    if mnemonic == "lshr":
        return Op.LSHR_EXACT if exact else Op.LSHR
    if mnemonic == "ashr":
        return Op.ASHR_EXACT if exact else Op.ASHR
    return None


_ICMP_MAP: dict[str, Op] = {
    "eq": Op.ICMP_EQ,
    "ne": Op.ICMP_NE,
    "ult": Op.ICMP_ULT,
    "ule": Op.ICMP_ULE,
    "ugt": Op.ICMP_UGT,
    "uge": Op.ICMP_UGE,
    "slt": Op.ICMP_SLT,
    "sle": Op.ICMP_SLE,
    "sgt": Op.ICMP_SGT,
    "sge": Op.ICMP_SGE,
}


def _parse_inst(line: str, line_no: int) -> IRInst | None:
    clean = _strip_metadata_and_comments(line)
    if not clean or clean in ("{", "}"):
        return None

    result: str | None = None
    rhs = clean
    if clean.startswith("%") and "=" in clean:
        lhs, rhs = clean.split("=", 1)
        result = lhs.strip()
        rhs = rhs.strip()

    # 1. alloca
    if rhs.startswith("alloca "):
        # e.g. alloca [16 x i32], align 16  OR  alloca i32, align 4
        m_arr = re.match(r"alloca\s+\[(\d+)\s+x\s+([^\]]+)\]", rhs)
        if m_arr:
            count = int(m_arr.group(1))
            elem_w = _parse_int_width(m_arr.group(2))
            return IRInst(
                result=result,
                kind="alloca",
                width=0,
                extra={"is_array": True, "array_len": count, "elem_width": elem_w},
                line_no=line_no,
                raw=clean,
            )
        m_scalar = re.match(r"alloca\s+(i\d+|ptr)", rhs)
        if m_scalar:
            w = _parse_int_width(m_scalar.group(1))
            return IRInst(
                result=result,
                kind="alloca",
                width=0,
                extra={"is_array": False, "scalar_width": w},
                line_no=line_no,
                raw=clean,
            )
        return IRInst(result=result, kind="alloca", extra={"is_array": False}, line_no=line_no, raw=clean)

    # 2. store
    if rhs.startswith("store "):
        # store [volatile] i32 %0, ptr %3, align 4
        m = re.match(r"store\s+(?:volatile\s+)?(i\d+|ptr)\s+([^,]+),\s*ptr\s+([^,]+)(?:,\s*align\s+(\d+))?", rhs)
        if m:
            w = _parse_int_width(m.group(1))
            val = _parse_operand(m.group(2), w)
            ptr = SSARef(m.group(3).strip(), 0)
            align = int(m.group(4)) if m.group(4) else 1
            return IRInst(
                result=None,
                kind="store",
                width=w,
                args=(val, ptr),
                extra={"align": align},
                line_no=line_no,
                raw=clean,
            )

    # 3. load
    if rhs.startswith("load "):
        # load [volatile] i32, ptr %3, align 4
        m = re.match(r"load\s+(?:volatile\s+)?(i\d+|ptr),\s*ptr\s+([^,]+)(?:,\s*align\s+(\d+))?", rhs)
        if m:
            w = _parse_int_width(m.group(1))
            ptr = SSARef(m.group(2).strip(), 0)
            align = int(m.group(3)) if m.group(3) else 1
            return IRInst(
                result=result,
                kind="load",
                width=w,
                args=(ptr,),
                extra={"align": align},
                line_no=line_no,
                raw=clean,
            )

    # 4. getelementptr
    if rhs.startswith("getelementptr "):
        # getelementptr [inbounds] [nuw] [nusw] [16 x i32], ptr %5, i64 0, i64 %26
        m_arr = re.match(
            r"getelementptr\s+(?:(?:inbounds|nuw|nusw)\s+)*\[(\d+)\s+x\s+([^\]]+)\],\s*ptr\s+([^,]+),\s*(.+)",
            rhs,
        )
        if m_arr:
            arr_len = int(m_arr.group(1))
            base = SSARef(m_arr.group(3).strip(), 0)
            idx_parts = [p.strip() for p in m_arr.group(4).split(",")]
            indices: list[IRValue] = []
            for part in idx_parts:
                pm = re.match(r"(i\d+)\s+(.+)", part)
                if pm:
                    iw = _parse_int_width(pm.group(1))
                    indices.append(_parse_operand(pm.group(2), iw))
            idx_val = indices[-1] if indices else ConstInt(64, 0)
            return IRInst(
                result=result,
                kind="gep",
                width=0,
                args=(base, idx_val),
                extra={"array_len": arr_len, "indices": indices},
                line_no=line_no,
                raw=clean,
            )
        # Scalar/pointer GEP: getelementptr [inbounds] [nuw] [nusw] i32, ptr %p, i64 %idx
        m_ptr = re.match(
            r"getelementptr\s+(?:(?:inbounds|nuw|nusw)\s+)*([^,]+),\s*ptr\s+([^,]+),\s*(i\d+)\s+([^,]+)",
            rhs,
        )
        if m_ptr:
            base = SSARef(m_ptr.group(2).strip(), 0)
            iw = _parse_int_width(m_ptr.group(3))
            idx_val = _parse_operand(m_ptr.group(4), iw)
            return IRInst(
                result=result,
                kind="gep",
                width=0,
                args=(base, idx_val),
                extra={"array_len": None},
                line_no=line_no,
                raw=clean,
            )

    # 5. binary arithmetic / bitwise / shift
    m_bin = re.match(
        r"^(add|sub|mul|udiv|sdiv|urem|srem|and|or|xor|shl|lshr|ashr)\s+((?:(?:nsw|nuw|exact|disjoint)\s+)*)(i\d+)\s+([^,]+),\s*(.+)$",
        rhs,
    )
    if m_bin:
        mnem = m_bin.group(1)
        flags = set(m_bin.group(2).split())
        w = _parse_int_width(m_bin.group(3))
        op = _binop_to_op(mnem, flags)
        if op is not None and w > 0:
            lhs_v = _parse_operand(m_bin.group(4), w)
            rhs_v = _parse_operand(m_bin.group(5), w)
            return IRInst(
                result=result,
                kind="op",
                width=w,
                op=op,
                args=(lhs_v, rhs_v),
                line_no=line_no,
                raw=clean,
            )

    # 6. icmp (including LLVM 20+ `samesign`)
    m_icmp = re.match(
        r"^icmp\s+(?:samesign\s+)?(eq|ne|ult|ule|ugt|uge|slt|sle|sgt|sge)\s+(i\d+)\s+([^,]+),\s*(.+)$",
        rhs,
    )
    if m_icmp:
        pred = m_icmp.group(1)
        w = _parse_int_width(m_icmp.group(2))
        lhs_v = _parse_operand(m_icmp.group(3), w)
        rhs_v = _parse_operand(m_icmp.group(4), w)
        return IRInst(
            result=result,
            kind="op",
            width=1,
            op=_ICMP_MAP[pred],
            args=(lhs_v, rhs_v),
            extra={"cmp_width": w},
            line_no=line_no,
            raw=clean,
        )

    # 7. select
    m_sel = re.match(r"^select\s+i1\s+([^,]+),\s*(i\d+)\s+([^,]+),\s*(i\d+)\s+(.+)$", rhs)
    if m_sel:
        c = _parse_operand(m_sel.group(1), 1)
        w = _parse_int_width(m_sel.group(2))
        t = _parse_operand(m_sel.group(3), w)
        f = _parse_operand(m_sel.group(5), w)
        return IRInst(
            result=result,
            kind="op",
            width=w,
            op=Op.SELECT,
            args=(c, t, f),
            line_no=line_no,
            raw=clean,
        )

    # 8. zext / sext / trunc (including LLVM 19+ `nneg`, `nuw`, `nsw`)
    m_cast = re.match(r"^(zext|sext|trunc)\s+(?:(?:nneg|nuw|nsw)\s+)*(i\d+)\s+(.+?)\s+to\s+(i\d+)$", rhs)
    if m_cast:
        cname = m_cast.group(1)
        src_w = _parse_int_width(m_cast.group(2))
        val = _parse_operand(m_cast.group(3), src_w)
        dst_w = _parse_int_width(m_cast.group(4))
        # Fits SimplyTheBest's i1 <-> iN pattern schema directly?
        if cname == "zext" and src_w == 1:
            return IRInst(result=result, kind="op", width=dst_w, op=Op.ZEXT, args=(val,), line_no=line_no, raw=clean)
        if cname == "sext" and src_w == 1:
            return IRInst(result=result, kind="op", width=dst_w, op=Op.SEXT, args=(val,), line_no=line_no, raw=clean)
        if cname == "trunc" and dst_w == 1:
            return IRInst(result=result, kind="op", width=1, op=Op.TRUNC, args=(val,), line_no=line_no, raw=clean)
        return IRInst(
            result=result,
            kind="cast_width",
            width=dst_w,
            args=(val,),
            extra={"cast_op": cname, "src_width": src_w, "dst_width": dst_w},
            line_no=line_no,
            raw=clean,
        )

    # 9. phi
    if rhs.startswith("phi "):
        m_phi = re.match(r"^phi\s+(i\d+|ptr)\s+(.+)$", rhs)
        if m_phi:
            w = _parse_int_width(m_phi.group(1))
            incoming: list[tuple[IRValue, str]] = []
            for pm in re.finditer(r"\[\s*([^,\]]+),\s*%([^\s\]]+)\s*\]", m_phi.group(2)):
                incoming.append((_parse_operand(pm.group(1), w), pm.group(2).strip()))
            return IRInst(
                result=result,
                kind="phi",
                width=w,
                args=tuple(v for v, _ in incoming),
                extra={"incoming": incoming},
                line_no=line_no,
                raw=clean,
            )

    # 10. br
    if rhs.startswith("br "):
        m_cbr = re.match(r"^br\s+i1\s+([^,]+),\s*label\s+%([^,]+),\s*label\s+%(.+)$", rhs)
        if m_cbr:
            cond = _parse_operand(m_cbr.group(1), 1)
            return IRInst(
                result=None,
                kind="br",
                args=(cond,),
                extra={"conditional": True, "true_bb": m_cbr.group(2).strip(), "false_bb": m_cbr.group(3).strip()},
                line_no=line_no,
                raw=clean,
            )
        m_ubr = re.match(r"^br\s+label\s+%(.+)$", rhs)
        if m_ubr:
            return IRInst(
                result=None,
                kind="br",
                extra={"conditional": False, "target_bb": m_ubr.group(1).strip()},
                line_no=line_no,
                raw=clean,
            )

    # 11. call (including LLVM intrinsics abs/umin/umax/smin/smax & safety checks)
    m_call = re.match(r"^(?:tail\s+)?call\s+(?:noundef\s+)?(\S+)\s+@([\w.\-$]+)\s*\((.*)\)", rhs)
    if m_call:
        ret_w = _parse_int_width(m_call.group(1))
        callee = m_call.group(2)
        raw_args = m_call.group(3).strip()
        call_args: list[IRValue] = []
        if raw_args:
            for part in raw_args.split(","):
                part = part.strip()
                # Strip attributes like noundef, signext, zeroext, immarg
                tokens = [t for t in part.split() if t not in ("noundef", "signext", "zeroext", "immarg", "nocapture", "readonly", "nonnull")]
                if len(tokens) >= 2:
                    aw = _parse_int_width(tokens[0])
                    call_args.append(_parse_operand(tokens[-1], aw))
        # Recognize LLVM integer intrinsics directly as Ops
        intrinsic_map = {
            "llvm.umin.": Op.UMIN,
            "llvm.umax.": Op.UMAX,
            "llvm.smin.": Op.SMIN,
            "llvm.smax.": Op.SMAX,
            "llvm.abs.": Op.ABS,
        }
        for prefix, iop in intrinsic_map.items():
            if callee.startswith(prefix) and ret_w > 0:
                if iop is Op.ABS and len(call_args) >= 1:
                    return IRInst(result=result, kind="op", width=ret_w, op=Op.ABS, args=(call_args[0],), line_no=line_no, raw=clean)
                if len(call_args) >= 2:
                    return IRInst(result=result, kind="op", width=ret_w, op=iop, args=(call_args[0], call_args[1]), line_no=line_no, raw=clean)
        return IRInst(
            result=result,
            kind="call",
            width=ret_w,
            args=tuple(call_args),
            extra={"callee": callee},
            line_no=line_no,
            raw=clean,
        )

    # 12. ret
    if rhs.startswith("ret "):
        return IRInst(result=None, kind="ret", line_no=line_no, raw=clean)

    return IRInst(result=result, kind="other", line_no=line_no, raw=clean)


def _rebuild_cfg(fn: IRFunction) -> None:
    label_to_bb = {bb.label: bb for bb in fn.blocks}
    for bb in fn.blocks:
        bb.preds = []
        bb.succs = []
    for bb in fn.blocks:
        if not bb.insts:
            continue
        term = bb.insts[-1]
        if term.kind == "br":
            if term.extra.get("conditional"):
                for tgt in (term.extra["true_bb"], term.extra["false_bb"]):
                    if tgt in label_to_bb and tgt not in bb.succs:
                        bb.succs.append(tgt)
                        label_to_bb[tgt].preds.append(bb.label)
            else:
                tgt = term.extra["target_bb"]
                if tgt in label_to_bb:
                    bb.succs.append(tgt)
                    label_to_bb[tgt].preds.append(bb.label)


def _substitute_inst(inst: IRInst, subst: dict[str, IRValue]) -> None:
    def rep(v: IRValue) -> IRValue:
        seen: set[str] = set()
        while isinstance(v, SSARef) and v.name in subst and v.name not in seen:
            seen.add(v.name)
            v = subst[v.name]
        return v

    inst.args = tuple(rep(a) for a in inst.args)
    if inst.kind == "phi" and "incoming" in inst.extra:
        inst.extra["incoming"] = [(rep(v), lbl) for v, lbl in inst.extra["incoming"]]


def promote_ssa_and_selects(fn: IRFunction) -> None:
    """Promote simple scalar stack allocas to SSA (mem2reg) and lift pure diamond
    ternaries (e.g. `(x < 16) ? x : 0`) to `select` instructions.

    This exposes real multi-instruction SSA DAGs and SSA value reuse directly
    from unoptimized Clang LLVM IR!
    """
    _rebuild_cfg(fn)

    # 1. Identify promotable scalar allocas (non-array allocas only used as ptr in load/store)
    scalar_allocas: set[str] = set()
    for bb in fn.blocks:
        for inst in bb.insts:
            if inst.kind == "alloca" and not inst.extra.get("is_array") and inst.result:
                scalar_allocas.add(inst.result)

    # Disqualify allocas whose address escapes (used in call/gep/store-value/other)
    for bb in fn.blocks:
        for inst in bb.insts:
            if inst.kind == "store":
                if isinstance(inst.args[0], SSARef) and inst.args[0].name in scalar_allocas:
                    scalar_allocas.discard(inst.args[0].name)
            elif inst.kind == "load":
                pass
            elif inst.kind == "call" and inst.extra.get("callee", "").startswith("llvm.lifetime."):
                pass
            else:
                for a in inst.args:
                    if isinstance(a, SSARef) and a.name in scalar_allocas:
                        scalar_allocas.discard(a.name)

    # 2. Propagate scalar alloca values across basic blocks (handles straight-line & diamond CFGs)
    block_out_env: dict[str, dict[str, IRValue]] = {}
    subst: dict[str, IRValue] = {}

    for bb in fn.blocks:
        # Merge predecessor environments: keep entries that agree across all visited preds
        env: dict[str, IRValue] = {}
        pred_envs = [block_out_env[p] for p in bb.preds if p in block_out_env]
        if len(pred_envs) == 1:
            env = dict(pred_envs[0])
        elif len(pred_envs) > 1:
            common_keys = set.intersection(*(set(pe.keys()) for pe in pred_envs))
            for k in common_keys:
                vals = [pe[k] for pe in pred_envs]
                if all(v == vals[0] for v in vals):
                    env[k] = vals[0]

        new_insts: list[IRInst] = []
        for inst in bb.insts:
            _substitute_inst(inst, subst)
            if inst.kind == "store" and isinstance(inst.args[1], SSARef) and inst.args[1].name in scalar_allocas:
                env[inst.args[1].name] = inst.args[0]
                continue
            if inst.kind == "load" and isinstance(inst.args[0], SSARef) and inst.args[0].name in scalar_allocas:
                ptr_name = inst.args[0].name
                if ptr_name in env and inst.result:
                    subst[inst.result] = env[ptr_name]
                    continue
            if inst.kind == "alloca" and inst.result in scalar_allocas:
                continue
            new_insts.append(inst)

        bb.insts = new_insts
        block_out_env[bb.label] = env

    # Apply final substitution pass
    for bb in fn.blocks:
        for inst in bb.insts:
            _substitute_inst(inst, subst)

    # 3. Lift pure diamond ternary CFGs into `select`:
    #    head: br i1 %c, label %t, label %f
    #    t: [pure ops], br label %join
    #    f: [pure ops], br label %join
    #    join: %r = phi iN [ %vt, %t ], [ %vf, %f ]
    changed = True
    while changed:
        changed = False
        _rebuild_cfg(fn)
        bb_map = {bb.label: bb for bb in fn.blocks}

        for head in list(fn.blocks):
            if not head.insts or head.insts[-1].kind != "br" or not head.insts[-1].extra.get("conditional"):
                continue
            cond = head.insts[-1].args[0]
            t_lbl = head.insts[-1].extra["true_bb"]
            f_lbl = head.insts[-1].extra["false_bb"]
            t_bb = bb_map.get(t_lbl)
            f_bb = bb_map.get(f_lbl)
            if t_bb is None or f_bb is None or t_lbl == f_lbl:
                continue
            if t_bb.preds != [head.label] or f_bb.preds != [head.label]:
                continue
            if len(t_bb.succs) != 1 or len(f_bb.succs) != 1 or t_bb.succs[0] != f_bb.succs[0]:
                continue
            join_lbl = t_bb.succs[0]
            join_bb = bb_map.get(join_lbl)
            if join_bb is None or set(join_bb.preds) != {t_lbl, f_lbl}:
                continue

            # Ensure t_bb and f_bb have no side effects (only pure ops/casts + final br)
            pure_kinds = {"op", "cast_width"}
            t_body = t_bb.insts[:-1]
            f_body = f_bb.insts[:-1]
            # Avoid speculating potentially-UB div/rem/shift inside select branches (soundness!)
            def _is_safe_to_speculate(ins: IRInst) -> bool:
                if ins.kind not in pure_kinds:
                    return False
                if ins.op in (Op.UDIV, Op.UREM):
                    return (
                        len(ins.args) == 2
                        and isinstance(ins.args[1], ConstInt)
                        and ins.args[1].value != 0
                    )
                if ins.op in (Op.UDIV_EXACT, Op.SDIV, Op.SDIV_EXACT, Op.SREM):
                    return False
                if ins.op in (Op.SHL, Op.LSHR, Op.ASHR):
                    return (
                        len(ins.args) == 2
                        and isinstance(ins.args[1], ConstInt)
                        and 0 <= ins.args[1].value < ins.width
                    )
                if ins.op in (
                    Op.SHL_NSW, Op.SHL_NUW, Op.SHL_NSW_NUW,
                    Op.LSHR_EXACT, Op.ASHR_EXACT,
                ):
                    return False
                return True

            if any(not _is_safe_to_speculate(i) for i in t_body + f_body):
                continue

            # Check phis at start of join_bb
            phis = []
            rest_join = []
            for inst in join_bb.insts:
                if inst.kind == "phi" and not rest_join:
                    phis.append(inst)
                else:
                    rest_join.append(inst)
            if not phis or any(p.width <= 0 for p in phis):
                continue

            # Merge head + t_body + f_body + select(s) + rest_join
            selects: list[IRInst] = []
            for p in phis:
                inc = dict((lbl, val) for val, lbl in p.extra["incoming"])
                if t_lbl not in inc or f_lbl not in inc:
                    selects = []
                    break
                selects.append(
                    IRInst(
                        result=p.result,
                        kind="op",
                        width=p.width,
                        op=Op.SELECT,
                        args=(cond, inc[t_lbl], inc[f_lbl]),
                        line_no=p.line_no,
                        raw=f"{p.result} = select i1 {cond}, i{p.width} {inc[t_lbl]}, i{p.width} {inc[f_lbl]}",
                    )
                )
            if not selects:
                continue

            head.insts = head.insts[:-1] + t_body + f_body + selects + rest_join
            # Rewrite any phi references to join_lbl -> head.label
            for bb in fn.blocks:
                for inst in bb.insts:
                    if inst.kind == "phi" and "incoming" in inst.extra:
                        inst.extra["incoming"] = [
                            (v, head.label if lbl == join_lbl else lbl)
                            for v, lbl in inst.extra["incoming"]
                        ]
            fn.blocks = [bb for bb in fn.blocks if bb.label not in (t_lbl, f_lbl, join_lbl)]
            changed = True
            break

    _rebuild_cfg(fn)


def parse_llvm_ir(text: str, source_file: str = "<memory>", promote: bool = True) -> IRModule:
    """Parse textual LLVM IR into an IRModule."""
    functions: list[IRFunction] = []
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i].strip()
        if line.startswith("define "):
            m = _DEFINE_RE.search(line)
            if not m:
                i += 1
                continue
            fn_name = m.group(1)
            raw_params = m.group(2).strip()
            params: list[tuple[str, int]] = []
            if raw_params:
                for idx, part in enumerate(raw_params.split(",")):
                    tokens = [
                        t
                        for t in part.strip().split()
                        if t not in ("noundef", "signext", "zeroext", "nocapture", "readonly", "nonnull", "noalias")
                    ]
                    if not tokens:
                        continue
                    pw = _parse_int_width(tokens[0])
                    pname = tokens[-1] if tokens[-1].startswith("%") else f"%{idx}"
                    params.append((pname, pw))

            blocks: list[IRBlock] = []
            entry_label = f"entry"
            cur_bb = IRBlock(label=entry_label)
            blocks.append(cur_bb)

            i += 1
            while i < len(lines):
                raw_line = lines[i]
                stripped = raw_line.strip()
                if stripped == "}":
                    break
                lm = _LABEL_RE.match(stripped)
                if lm and not stripped.startswith(";"):
                    lbl = lm.group(1)
                    if cur_bb.label == entry_label and not cur_bb.insts:
                        cur_bb.label = lbl
                    else:
                        cur_bb = IRBlock(label=lbl)
                        blocks.append(cur_bb)
                else:
                    inst = _parse_inst(stripped, i + 1)
                    if inst is not None:
                        cur_bb.insts.append(inst)
                i += 1

            fn = IRFunction(name=fn_name, params=params, blocks=blocks, source_file=source_file)
            if promote:
                promote_ssa_and_selects(fn)
            else:
                _rebuild_cfg(fn)
            functions.append(fn)
        i += 1

    return IRModule(functions=functions, source_file=source_file)


def compile_c_to_ir(c_path: str | Path, opt_level: str = "unopt") -> IRModule:
    """Compile a C source file to LLVM IR via clang and parse into IRModule."""
    clang = shutil.which("clang")
    if clang is None:
        raise RuntimeError("clang not found in PATH; install clang or pass .ll LLVM IR files")
    c_path = Path(c_path)
    if opt_level == "unopt":
        cmd = [clang, "-S", "-emit-llvm", "-O1", "-Xclang", "-disable-llvm-passes", "-o", "-", str(c_path)]
    else:
        cmd = [clang, "-S", "-emit-llvm", f"-{opt_level}", "-o", "-", str(c_path)]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"clang failed on {c_path}:\n{proc.stderr}")
    return parse_llvm_ir(proc.stdout, source_file=str(c_path), promote=(opt_level == "unopt"))


def load_ir_file(path: str | Path) -> IRModule:
    """Load either a .c file (via clang) or a .ll LLVM IR file."""
    p = Path(path)
    if p.suffix in (".c", ".i"):
        return compile_c_to_ir(p)
    return parse_llvm_ir(p.read_text(encoding="utf-8"), source_file=str(p))
