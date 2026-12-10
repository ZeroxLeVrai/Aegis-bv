"""Aegis-bv Omega — Jumeau micro-architectural (module 14/20, axe 5).

Deux composants, une seule vérité de référence :

  1. Un mini-backend SSA mono-passe (inspiré QBE / TPDE) qui abaisse les
     5-tuples `(op, r1, r2, r3, imm)` de ir.py vers une LISTE D'INSTRUCTIONS
     NATIVES pour x86-64 (AVX2/AVX-512), ARM64 (NEON/SVE2) et RISC-V
     (RV64G + Zba). Allocation linéaire avec suivi des plages de vivacité
     et réutilisation immédiate des registres morts ; débordement (spill)
     déterministe quand le pool est saturé.
  2. Un simulateur de pipeline cycle-APPROXIMATIF (mini-MCA embarqué) :
     réservation de ports, latences par classe d'instruction, chemin
     critique RAW, débit réciproque, pression de registres, octets de code
     et énergie relative en picojoules ENTIERS.

HONNÊTETÉ ABSOLUE (règle d'or du dépôt) :
  * Ce module ne prouve RIEN et ne produit AUCUN candidat. Il ne modifie
    JAMAIS un statut : il ne fait que MESURER et CLASSER des programmes
    déjà validés par la chaîne d'oracles (diff_check → Bitwuzla → Lean 4).
  * Les tables de latence/ports/énergie sont des MODÈLES ANALYTIQUES
    APPROCHÉS, inspirés des manuels d'optimisation publics — ce ne sont PAS
    des mesures cycle-exactes. La seule source de chiffres matériels réels
    est `llvm-mca` (optionnel, fail-soft) ; absent, rien n'est inventé.
  * L'assembleur produit est une LISTE D'ABAISSMENT destinée à l'inspection
    et au modèle de coût : le prologue ABI et la piscine de constantes
    vectorielles sont résumés, pas un traduction unitaire assemblable seule.
  * Combinaisons (op, largeur, arch) non abaissées => ok=False avec un code
    machine explicite. Jamais de métrique fabriquée.

Noyau natif Rust compilé à la volée dans `.build/aegis_uarch_twin` (même
patron que engine.rs / tcb_guard.py), multi-cœurs via le mode batch `B`.
Contre-vérification différentielle SYSTÉMATIQUE contre le Python de
référence : le moindre écart désactive définitivement le binaire.

Python stdlib pur, zéro dépendance externe. Commentaires en français ;
identifiants, statuts, codes et clés JSON en anglais.
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from typing import Any, Dict, List, Optional, Sequence, Tuple

try:  # convention d'import à plat du dépôt, avec repli paquet
    import ir as _ir
except ImportError:  # pragma: no cover - contexte paquet pur
    from aegis_bv import ir as _ir

__all__ = [
    "ARCHES", "CLASSES", "DEFAULT_WEIGHTS", "NATIVE_ARCHES",
    "compile_native", "disable_native", "emit_asm", "evaluate",
    "evaluate_bulk", "native_available", "pareto_front",
    "refine_with_mca", "score_candidate", "self_test", "sha256_text",
]

_HERE = os.path.dirname(os.path.abspath(__file__))
_BUILD_DIR = os.path.join(_HERE, ".build")
_BIN = os.path.join(_BUILD_DIR, "aegis_uarch_twin")
_SRC = os.path.join(_BUILD_DIR, "uarch_twin_kernel.rs")
_STAMP = os.path.join(_BUILD_DIR, "uarch_twin.stamp")
_FLAGS = ("-C", "opt-level=3", "-C", "panic=abort", "-C", "codegen-units=1")

ARCHES = ("x86_64_zen4", "x86_64_golden_cove", "arm64_neoverse_v2", "riscv64_u74")
DEFAULT_ARCH = "x86_64_zen4"

# Classes de micro-opérations (l'ORDRE est le contrat de parité avec Rust).
CLASSES = (
    "add", "sub", "logic", "shift", "lea", "mul", "mulhu", "div", "rem",
    "cmp", "setcc", "cmov", "movimm", "movreg", "zero", "valu", "vlogic",
    "vshift", "ternlog", "shuffle", "pmadd", "movmask", "spillst",
    "spillld", "vnot", "seq", "neg", "andn", "vmovimm",
)
_CLS = {name: k for k, name in enumerate(CLASSES)}

# Table de base (latence, débit réciproque, masque de ports, pJ, octets).
_BASE: Tuple[Tuple[int, int, int, int, int], ...] = (
    (1, 1, 0b001111, 12, 3),    # add
    (1, 1, 0b001111, 12, 3),    # sub
    (1, 1, 0b001111, 12, 3),    # logic
    (1, 1, 0b000110, 18, 4),    # shift
    (1, 1, 0b001111, 14, 4),    # lea
    (3, 1, 0b000010, 90, 4),    # mul
    (3, 1, 0b000010, 110, 4),   # mulhu
    (20, 18, 0b000010, 900, 4),  # div
    (20, 18, 0b000010, 950, 8),  # rem
    (1, 1, 0b001111, 10, 3),    # cmp
    (1, 1, 0b001111, 12, 3),    # setcc
    (1, 1, 0b001111, 14, 4),    # cmov
    (1, 1, 0b001111, 10, 7),    # movimm
    (1, 1, 0b001111, 8, 3),     # movreg
    (1, 1, 0b001111, 6, 3),     # zero
    (1, 1, 0b001111, 30, 4),    # valu
    (1, 1, 0b001111, 30, 4),    # vlogic
    (1, 1, 0b000110, 40, 4),    # vshift
    (1, 1, 0b001111, 45, 6),    # ternlog
    (1, 1, 0b000110, 45, 6),    # shuffle
    (3, 1, 0b000011, 120, 5),   # pmadd
    (3, 1, 0b000011, 90, 4),    # movmask
    (1, 1, 0b110000, 60, 5),    # spillst
    (4, 1, 0b110000, 70, 5),    # spillld
    (1, 1, 0b001111, 30, 4),    # vnot
    (1, 1, 0b001111, 12, 4),    # seq
    (1, 1, 0b001111, 12, 3),    # neg
    (1, 1, 0b001111, 14, 4),    # andn
    (1, 1, 0b110000, 35, 6),    # vmovimm
)

# Surcharges par micro-architecture : (arch_index, classe) -> tuple complet.
# 0 = zen4 (6 ports), 1 = golden_cove (8 ports), 2 = neoverse_v2 (8 ports),
# 3 = u74 (2 ports, in-order bi-issue).
_OVERRIDES: Dict[Tuple[int, str], Tuple[int, int, int, int, int]] = {
    (1, "add"): (1, 1, 0b00011111, 12, 3),
    (1, "sub"): (1, 1, 0b00011111, 12, 3),
    (1, "logic"): (1, 1, 0b00011111, 12, 3),
    (1, "shift"): (1, 1, 0b00100010, 18, 4),
    (1, "lea"): (1, 1, 0b00011111, 14, 4),
    (1, "cmp"): (1, 1, 0b00011111, 10, 3),
    (1, "setcc"): (1, 1, 0b00011111, 12, 3),
    (1, "cmov"): (1, 1, 0b00011111, 14, 4),
    (1, "movimm"): (1, 1, 0b00011111, 10, 7),
    (1, "movreg"): (1, 1, 0b00011111, 8, 3),
    (1, "zero"): (1, 1, 0b00011111, 6, 3),
    (1, "seq"): (1, 1, 0b00011111, 12, 4),
    (1, "neg"): (1, 1, 0b00011111, 12, 3),
    (1, "andn"): (1, 1, 0b00011111, 14, 4),
    (1, "valu"): (1, 1, 0b00100011, 30, 4),
    (1, "vlogic"): (1, 1, 0b00100011, 30, 4),
    (1, "vnot"): (1, 1, 0b00100011, 30, 4),
    (1, "vshift"): (1, 1, 0b00100010, 40, 4),
    (1, "ternlog"): (1, 1, 0b00100011, 45, 6),
    (1, "shuffle"): (1, 1, 0b00100010, 45, 6),
    (1, "pmadd"): (3, 1, 0b00000011, 120, 5),
    (1, "movmask"): (3, 1, 0b00100011, 90, 4),
    (1, "spillst"): (1, 1, 0b11000000, 60, 5),
    (1, "spillld"): (4, 1, 0b11000000, 70, 5),
    (1, "vmovimm"): (1, 1, 0b11000000, 35, 6),
    (2, "add"): (1, 1, 0b00001111, 12, 4),
    (2, "sub"): (1, 1, 0b00001111, 12, 4),
    (2, "logic"): (1, 1, 0b00001111, 12, 4),
    (2, "shift"): (1, 1, 0b00000011, 18, 4),
    (2, "lea"): (1, 1, 0b00001111, 16, 4),
    (2, "mul"): (3, 1, 0b00000010, 80, 4),
    (2, "mulhu"): (3, 1, 0b00000010, 95, 4),
    (2, "div"): (12, 10, 0b00000010, 600, 4),
    (2, "rem"): (13, 11, 0b00000010, 650, 8),
    (2, "cmp"): (1, 1, 0b00001111, 10, 4),
    (2, "setcc"): (1, 1, 0b00001111, 12, 4),
    (2, "cmov"): (1, 1, 0b00001111, 14, 4),
    (2, "movimm"): (1, 1, 0b00001111, 10, 4),
    (2, "movreg"): (1, 1, 0b00001111, 8, 4),
    (2, "zero"): (1, 1, 0b00001111, 6, 4),
    (2, "seq"): (1, 1, 0b00001111, 12, 4),
    (2, "neg"): (1, 1, 0b00001111, 12, 4),
    (2, "andn"): (1, 1, 0b00001111, 14, 4),
    (2, "valu"): (1, 1, 0b11110000, 26, 4),
    (2, "vlogic"): (1, 1, 0b11110000, 26, 4),
    (2, "vnot"): (1, 1, 0b11110000, 26, 4),
    (2, "vshift"): (1, 1, 0b11110000, 34, 4),
    (2, "ternlog"): (1, 1, 0b11110000, 30, 4),
    (2, "shuffle"): (2, 1, 0b11110000, 40, 4),
    (2, "pmadd"): (3, 1, 0b11110000, 110, 4),
    (2, "movmask"): (4, 2, 0b11110000, 95, 12),
    (2, "spillst"): (1, 1, 0b00000011, 55, 4),
    (2, "spillld"): (4, 1, 0b00000011, 65, 4),
    (2, "vmovimm"): (1, 1, 0b00000011, 30, 4),
    (3, "add"): (1, 1, 0b11, 14, 4),
    (3, "sub"): (1, 1, 0b11, 14, 4),
    (3, "logic"): (1, 1, 0b11, 14, 4),
    (3, "shift"): (1, 1, 0b01, 20, 4),
    (3, "lea"): (1, 1, 0b11, 16, 4),
    (3, "mul"): (4, 2, 0b01, 120, 4),
    (3, "mulhu"): (4, 2, 0b01, 130, 4),
    (3, "div"): (34, 34, 0b01, 1400, 4),
    (3, "rem"): (34, 34, 0b01, 1450, 4),
    (3, "cmp"): (1, 1, 0b11, 12, 4),
    (3, "setcc"): (1, 1, 0b11, 14, 4),
    (3, "cmov"): (1, 1, 0b11, 16, 4),
    (3, "movimm"): (1, 1, 0b11, 12, 4),
    (3, "movreg"): (1, 1, 0b11, 10, 4),
    (3, "zero"): (1, 1, 0b11, 8, 4),
    (3, "seq"): (1, 1, 0b11, 14, 4),
    (3, "neg"): (1, 1, 0b11, 14, 4),
    (3, "andn"): (1, 1, 0b11, 16, 4),
    (3, "spillst"): (1, 1, 0b10, 70, 4),
    (3, "spillld"): (3, 1, 0b10, 80, 4),
}

NPORTS = (6, 8, 8, 2)
# Largeur vectorielle native (bits) ; 0 = pas d'extension vectorielle.
_VBITS = (256, 512, 128, 0)
# Pool de registres PHYSIQUES (ids 0..S-1 scalaires, 100.. vectoriels).
_GPR = {
    0: ("rcx", "rbx", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11",
        "r12", "r13", "r14"),
    1: ("rcx", "rbx", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11",
        "r12", "r13", "r14"),
    2: tuple("x%d" % k for k in range(18)),
    3: ("a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7",
        "t0", "t1", "t2", "t3", "t4", "t5"),
}
_VREG = {
    0: tuple("ymm%d" % k for k in range(16)),
    1: tuple("zmm%d" % k for k in range(16)),
    2: tuple("v%d" % k for k in range(32)),
    3: (),
}
_ARG_GPR = {0: ("rdi", "rsi"), 1: ("rdi", "rsi"),
            2: ("x0", "x1"), 3: ("a0", "a1")}
# Sous-registres x86 pour les largeurs étroites (wrap naturel modulo 2^w).
_X86_SUB = {
    "rcx": ("cl", "cx", "ecx"), "rbx": ("bl", "bx", "ebx"),
    "rbp": ("bpl", "bp", "ebp"), "rsi": ("sil", "si", "esi"),
    "rdi": ("dil", "di", "edi"), "rax": ("al", "ax", "eax"),
    "rdx": ("dl", "dx", "edx"),
}
for _k in range(8, 15):
    _X86_SUB["r%d" % _k] = ("r%db" % _k, "r%dw" % _k, "r%dd" % _k)

DEFAULT_WEIGHTS = {"critical_path": 1.0, "cycles": 1.0, "code_bytes": 0.05,
                   "energy_pj": 0.002, "ir_cost": 0.5}

_SHIFT_OPS = tuple(_ir.SHIFTS)
_IMM_SHIFT = _SHIFT_OPS + ("vshl32",)
_ARITY3 = ("select", "lut3")


def sha256_text(text: str) -> str:
    """SHA-256 hexadécimal d'un texte UTF-8."""
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _table(ai: int, cls: int) -> Tuple[int, int, int, int, int]:
    ov = _OVERRIDES.get((ai, CLASSES[cls]))
    return ov if ov is not None else _BASE[cls]


def _is_vec(width: int) -> bool:
    return width >= 128


def _lanes(ai: int, width: int) -> int:
    vb = _VBITS[ai]
    if vb == 0:
        return 0
    return max(1, (width + vb - 1) // vb)


def _needs_mask(ai: int, width: int) -> int:
    """Masque à appliquer après chaque op scalaire (0 = wrap natif)."""
    if ai <= 1:
        return 0                      # sous-registres x86 : wrap naturel
    if ai == 2:
        return (1 << width) - 1 if width < 32 else 0
    return (1 << width) - 1 if width < 64 else 0


def _gpr_name(ai: int, pid: int, width: int) -> str:
    base = _GPR[ai][pid]
    if ai <= 1 and width in (8, 16, 32):
        return _X86_SUB[base][{8: 0, 16: 1, 32: 2}[width]]
    if ai == 2 and width == 32:
        return "w" + base[1:]
    return base


def _vreg_name(ai: int, pid: int, lane: int, width: int) -> str:
    # pid est un identifiant de pool (>=100 pour les vregs) : offset -100.
    base = _VREG[ai][pid - 100] if pid >= 100 else _VREG[ai][pid]
    if ai == 2:
        return base + (".16b" if width >= 128 else "")
    return base


def _imm(ai: int, value: int) -> str:
    return ("#%d" % value) if ai == 2 else str(value)


def _heximm(ai: int, value: int) -> str:
    return ("#0x%x" % value) if ai == 2 else ("0x%x" % value)


# ───────────────────── Sélection d'instructions + allocation ─────────────────
class _Backend:
    """Mini-backend mono-passe : vivacité, allocation, fusion, émission.

    Toutes les décisions sont DÉTERMINISTES et identiques dans le noyau
    Rust : c'est le contrat de parité différentielle.
    """

    def __init__(self, prog, consts, n_inputs, width, ai):
        self.prog = [tuple(p) for p in prog]
        self.consts = list(consts)
        self.n = n_inputs
        self.width = width
        self.ai = ai
        self.vec = _is_vec(width)
        self.lanes = _lanes(ai, width) if self.vec else 1
        self.mask = _needs_mask(ai, width)
        self.nb = n_inputs + len(consts)
        self.mops: List[Tuple[int, int, Tuple[int, ...], str]] = []
        self.codes: List[str] = []
        self.spills = 0
        self.max_regs = 0
        self._cur = -1
        self.loc: Dict[int, Tuple[int, ...]] = {}
        self.slot: Dict[int, int] = {}
        self.owner: Dict[int, int] = {}
        self.free_s = [k for k in range(len(_GPR[ai]))]
        self.free_v = [100 + k for k in range(len(_VREG[ai]))]
        self.nslots = 0
        self.fuse: Dict[int, int] = {}
        self.reads: List[Tuple[int, ...]] = []
        self.last: Dict[int, int] = {}
        self.uses: Dict[int, int] = {}

    # -- vivacité et fusion ---------------------------------------------------
    def _data_reads(self, inst) -> Tuple[int, ...]:
        op = inst[0]
        if op in _IMM_SHIFT:
            return (inst[1],)
        if op in _ARITY3:
            return (inst[1], inst[2], inst[3])
        if _ir.EXT_ARITY.get(op) == 1:
            return (inst[1],)
        return (inst[1], inst[2])

    def prepare(self) -> bool:
        prog, nb = self.prog, self.nb
        if self.vec and self.lanes == 0:
            self.codes.append("width_unsupported_by_arch")
            return False
        for inst in prog:
            op = inst[0]
            if op not in _ir.OPS:
                self.codes.append("op_unknown")
                return False
            if op in _ir.SIMD_OPS:
                if not self.vec or not _ir.simd_width_ok(op, self.width):
                    self.codes.append("op_unsupported_by_arch")
                    return False
            elif self.vec:
                self.codes.append("op_unsupported_by_arch")
                return False
            if op in ("udiv", "urem") and self.width < 32:
                self.codes.append("op_unsupported_at_width")
                return False
            if op == "mulhu" and (self.width < 32 or self.vec):
                self.codes.append("op_unsupported_at_width")
                return False
        raw = [self._data_reads(p) for p in prog]
        for k, rs in enumerate(raw):
            for v in rs:
                self.uses[v] = self.uses.get(v, 0) + 1
        final = nb + len(prog) - 1
        self.uses[final] = self.uses.get(final, 0) + 1
        # Fusion shift+add (une seule consommation, montant 1..3, scalaire).
        if not self.vec and self.width in (32, 64):
            for i, inst in enumerate(prog):
                if inst[0] != "shl":
                    continue
                amt = _ir.shift_amt(inst, self.consts, self.n, self.width)
                if amt not in (1, 2, 3):
                    continue
                dest = nb + i
                if self.uses.get(dest, 0) != 1:
                    continue
                for j in range(i + 1, len(prog)):
                    if dest in raw[j]:
                        if prog[j][0] == "add" and raw[j][0] != raw[j][1]:
                            self.fuse[i] = j
                        break
        self.reads = list(raw)
        for i, j in self.fuse.items():
            a = prog[i][1]
            self.reads[j] = tuple(a if v == nb + i else v for v in raw[j])
            self.uses[nb + i] = 0
            self.uses[a] = self.uses.get(a, 0) + 1
        for k, rs in enumerate(self.reads):
            if k in self.fuse:
                continue
            for v in rs:
                if self.last.get(v, -1) < k:
                    self.last[v] = k
        self.last[final] = len(prog)
        return True

    # -- allocation -----------------------------------------------------------
    def _pool(self):
        return self.free_v if self.vec else self.free_s

    def _take(self, count: int) -> Optional[List[int]]:
        pool = self._pool()
        if len(pool) >= count:
            return [pool.pop(0) for _ in range(count)]
        return None

    def _release(self, v: int) -> None:
        regs = self.loc.pop(v, None)
        if regs is None:
            return
        pool = self._pool()
        for r in regs:
            self.owner.pop(r, None)
            pool.append(r)
        pool.sort()

    def _spill_one(self, avoid: Tuple[int, ...]) -> bool:
        best, best_key = None, None
        for v, regs in self.loc.items():
            if v in avoid:
                continue
            if (regs[0] >= 100) != self.vec:
                continue
            key = (-self.last.get(v, -1), v)
            if best_key is None or key < best_key:
                best, best_key = v, key
        if best is None:
            return False
        regs = self.loc[best]
        off = self.nslots * 8
        self.nslots += 1
        self.slot[best] = off
        for r in regs:
            self.mops.append((_CLS["spillst"], -1, (r,),
                              self._spill_text(True, r, off)))
        self._release(best)
        self.spills += 1
        return True

    def _alloc(self, v: int, count: int, avoid=()) -> bool:
        got = self._take(count)
        while got is None:
            if not self._spill_one(tuple(avoid) + (v,)):
                self.codes.append("register_pool_exhausted")
                return False
            got = self._take(count)
        self.loc[v] = tuple(got)
        for r in got:
            self.owner[r] = v
        live = len(self.loc)
        if live > self.max_regs:
            self.max_regs = live
        return True

    def _spill_text(self, store: bool, reg: int, off: int) -> str:
        ai = self.ai
        name = (self._rn(reg) if reg >= 100 else _gpr_name(ai, reg, 64))
        if ai <= 1:
            sz = "qword"
            return ("mov %s ptr [rsp + %d], %s" % (sz, off, name)) if store \
                else ("mov %s, %s ptr [rsp + %d]" % (name, sz, off))
        if ai == 2:
            return ("str %s, [sp, #%d]" % (name, off)) if store \
                else ("ldr %s, [sp, #%d]" % (name, off))
        return ("sd %s, %d(sp)" % (name, off)) if store \
            else ("ld %s, %d(sp)" % (name, off))

    def _rn(self, pid: int) -> str:
        if pid >= 100:
            return _VREG[self.ai][pid - 100]
        return _GPR[self.ai][pid]

    def _vec_arg_text(self, pid: int, v: int) -> str:
        """Texte de la copie entrée ABI scalaire -> registre vectoriel."""
        arg = _ARG_GPR[self.ai][v]
        if self.ai <= 1:
            return "vmovq xmm%d, %s" % (pid - 100, arg)
        return "fmov %s, %s" % (self._rn(pid), arg)

    def _ensure(self, v: int, avoid=()) -> bool:
        if v in self.loc:
            return True
        if v in self.slot:
            cnt = self.lanes if self.vec else 1
            if not self._alloc(v, cnt, avoid):
                return False
            for r in self.loc[v]:
                self.mops.append((_CLS["spillld"], r, (),
                                  self._spill_text(False, r, self.slot[v])))
            del self.slot[v]
            return True
        if v < self.n:
            if self.vec:
                # Entrée ABI en mode vectoriel : allouer un vreg et copier
                # depuis le registre d'argument scalaire (sinon le pool vec
                # ne contient aucun nom _ARG_GPR -> abi_register_unavailable).
                if not self._alloc(v, self.lanes, avoid):
                    return False
                for r in self.loc[v]:
                    self.mops.append((_CLS["movreg"], r, (),
                                      self._vec_arg_text(r, v)))
                return True
            name = _ARG_GPR[self.ai][v]
            pool = self._pool()
            pid = next((k for k in pool if self._rn(k) == name), None)
            if pid is None:
                self.codes.append("abi_register_unavailable")
                return False
            pool.remove(pid)
            self.loc[v] = (pid,)
            self.owner[pid] = v
            return True
        if v < self.nb:
            val = self.consts[v - self.n] & ((1 << self.width) - 1)
            cnt = self.lanes if self.vec else 1
            if not self._alloc(v, cnt, avoid):
                return False
            for lane, r in enumerate(self.loc[v]):
                if self.vec:
                    piece = (val >> (_VBITS[self.ai] * lane)) & \
                        ((1 << _VBITS[self.ai]) - 1)
                    self.mops.append((_CLS["vmovimm"], r, (),
                                      "%s %s, %s" % (
                                          "vmovdqa" if self.ai <= 1 else "ldr",
                                          self._rn(r), _heximm(self.ai, piece))))
                else:
                    self.mops.append((_CLS["movimm"], r, (),
                                      "%s %s, %s" % (
                                          "li" if self.ai == 3 else "mov",
                                          _gpr_name(self.ai, r, self.width),
                                          _imm(self.ai, val))))
            return True
        self.codes.append("value_not_defined")
        return False

    # -- émission -------------------------------------------------------------
    def emit(self, cls: str, dst: int, srcs: Sequence[int], text: str) -> None:
        self.mops.append((_CLS[cls], dst, tuple(srcs), text))

    def run(self) -> bool:
        if not self.prepare():
            return False
        for v in range(self.n):
            if not self._ensure(v):
                return False
        for i, inst in enumerate(self.prog):
            if i in self.fuse:
                continue
            if not self.lower(i, inst):
                return False
            for v in self.reads[i]:
                # Release à la dernière utilisation. PAS de garde « fused » :
                # la dest d'un shift fusionné (nb+i) n'est jamais allouée, et
                # la dest du add fusionné (nb+j) se relâche normalement — une
                # garde ici divergeait du noyau natif (parité it.3).
                if self.last.get(v, -1) == i:
                    self._release(v)
            dest = self.nb + i
            if dest not in self.loc and self.last.get(dest, -1) >= i:
                if not self._alloc(dest, self.lanes if self.vec else 1):
                    return False
        return not self.codes

    # -- abaissement d'une instruction ---------------------------------------
    def lower(self, i: int, inst) -> bool:
        op, r1, r2, r3, imm = inst
        ai, w, nb = self.ai, self.width, self.nb
        dest = nb + i
        # Correctif parité it.3 : _lower_scalar référence self._cur pour
        # retrouver l'instruction de shift fusionnée — sans cette assignation
        # la fusion shift+add (lea/add+lsl/shNadd) levait AttributeError.
        self._cur = i
        fused = [k for k, j in self.fuse.items() if j == i]
        shift_src = None
        if fused:
            k = fused[0]
            shift_src = (self.prog[k][1],
                         _ir.shift_amt(self.prog[k], self.consts, self.n, w))
        need = list(self.reads[i])
        for v in need:
            if not self._ensure(v, tuple(need)):
                return False
        if not self._alloc(dest, self.lanes if self.vec else 1, tuple(need)):
            return False
        d = self.loc[dest]
        if self.vec:
            return self._lower_vec(op, r1, r2, r3, imm, d)
        return self._lower_scalar(op, r1, r2, r3, imm, d, shift_src, dest)

    def _s(self, v: int, lane: int = 0) -> str:
        regs = self.loc[v]
        pid = regs[lane] if lane < len(regs) else regs[0]
        return (_vreg_name(self.ai, pid, lane, self.width) if self.vec
                else _gpr_name(self.ai, pid, self.width))

    def _lower_scalar(self, op, r1, r2, r3, imm, d, shift_src, dest) -> bool:
        ai, w = self.ai, self.width
        dd = _gpr_name(ai, d[0], w)
        pid = d[0]
        amt = _ir.shift_amt((op, r1, r2, r3, imm), self.consts, self.n, w) \
            if op in _IMM_SHIFT else 0
        # Fusion shift+add -> lea / add+lsl / shNadd. D'ABORD : r1 peut être
        # la dest du shift fusionné (jamais allouée) — ne PAS déréférencer
        # self.loc[r1] sur ce chemin.
        if shift_src is not None and op == "add":
            sv, k = shift_src
            fused_dest = self.nb + [x for x, j in self.fuse.items()
                                    if j == self._cur][0]
            # l'opérande non issue du shift
            other = r2 if r1 == fused_dest else r1
            bs = self._s(sv)
            bo = self._s(other)
            if ai <= 1:
                self.emit("lea", pid, (self.loc[sv][0], self.loc[other][0]),
                          "lea %s, [%s + %s*%d]" % (
                              _gpr_name(ai, pid, 64),
                              _gpr_name(ai, self.loc[sv][0], 64),
                              _gpr_name(ai, self.loc[other][0], 64), 1 << k))
            elif ai == 2:
                self.emit("lea", pid, (self.loc[sv][0], self.loc[other][0]),
                          "add %s, %s, %s, lsl #%d" % (dd, bo, bs, k))
            else:
                self.emit("lea", pid, (self.loc[sv][0], self.loc[other][0]),
                          "sh%dadd %s, %s, %s" % (k, dd, bs, bo))
            return self._post_mask(pid, dd)
        a = self._s(r1)
        # Zéro-idiome : sub/xor d'un registre avec lui-même.
        if op in ("sub", "xor") and r1 == r2:
            mn = {"0": "xor", "1": "xor", "2": "eor", "3": "xor"}[str(ai)]
            if ai <= 1:
                # x86 2-opérandes : xor dd, dd ( resultat 0 quel que soit a).
                self.emit("zero", pid, (), "%s %s, %s" % (mn, dd, dd))
            else:
                self.emit("zero", pid, (), "%s %s, %s, %s" % (mn, dd, a, a))
            return True
        if op in ("add", "sub", "xor", "and", "or"):
            b = self._s(r2)
            cls = "add" if op == "add" else ("sub" if op == "sub" else "logic")
            if ai <= 1:
                # x86 2-opérandes : matérialiser dd <- a avant l'opération,
                # sinon l'opérande a est perdue (listing infidèle).
                self.emit("movreg", pid, (self.loc[r1][0],),
                          "mov %s, %s" % (dd, a))
                mn = {"add": "add", "sub": "sub", "xor": "xor",
                      "and": "and", "or": "or"}[op]
                self.emit(cls, pid, (self.loc[r1][0], self.loc[r2][0]),
                          "%s %s, %s" % (mn, dd, b))
            elif ai == 2:
                mn = {"add": "add", "sub": "sub", "xor": "eor",
                      "and": "and", "or": "orr"}[op]
                self.emit(cls, pid, (self.loc[r1][0], self.loc[r2][0]),
                          "%s %s, %s, %s" % (mn, dd, a, b))
            else:
                mn = {"add": "add", "sub": "sub", "xor": "xor",
                      "and": "and", "or": "or"}[op]
                self.emit(cls, pid, (self.loc[r1][0], self.loc[r2][0]),
                          "%s %s, %s, %s" % (mn, dd, a, b))
            return self._post_mask(pid, dd)
        if op in _SHIFT_OPS:
            return self._lower_shift(op, r1, amt, pid, dd, a)
        if op == "mul":
            b = self._s(r2)
            mn = "imul" if ai <= 1 else "mul"
            if ai <= 1:
                # x86 : dd <- a puis imul dd, b (imul 2-opérandes).
                self.emit("movreg", pid, (self.loc[r1][0],),
                          "mov %s, %s" % (dd, a))
                self.emit("mul", pid, (self.loc[r1][0], self.loc[r2][0]),
                          "%s %s, %s" % (mn, dd, b))
            else:
                self.emit("mul", pid, (self.loc[r1][0], self.loc[r2][0]),
                          "%s %s, %s, %s" % (mn, dd, a, b))
            return self._post_mask(pid, dd)
        if op == "mulhu":
            b = self._s(r2)
            if ai <= 1:
                self.emit("mulhu", pid, (self.loc[r1][0], self.loc[r2][0]),
                          "mulx %s, %s, %s" % (_gpr_name(ai, pid, 64),
                                               _gpr_name(ai, self.loc[r1][0], 64),
                                               _gpr_name(ai, self.loc[r2][0], 64)))
            elif ai == 2:
                self.emit("mulhu", pid, (self.loc[r1][0], self.loc[r2][0]),
                          "umulh %s, %s, %s" % (dd, a, b))
            else:
                self.emit("mulhu", pid, (self.loc[r1][0], self.loc[r2][0]),
                          "mulhu %s, %s, %s" % (dd, a, b))
            if w == 32 and ai == 3:
                self.emit("shift", pid, (pid,), "srli %s, %s, 32" % (dd, dd))
            return self._post_mask(pid, dd)
        if op in ("udiv", "urem"):
            b = self._s(r2)
            cls = "div" if op == "udiv" else "rem"
            if ai <= 1:
                self.emit(cls, pid, (self.loc[r1][0], self.loc[r2][0]),
                          "%s %s" % ("div" if op == "udiv" else "div", dd))
            elif ai == 2:
                self.emit(cls, pid, (self.loc[r1][0], self.loc[r2][0]),
                          "%s %s, %s, %s" % ("udiv" if op == "udiv" else "udiv",
                                             dd, a, b))
                if op == "urem":
                    self.emit("rem", pid, (pid, self.loc[r2][0]),
                              "msub %s, %s, %s, %s" % (dd, dd, b, a))
            else:
                self.emit(cls, pid, (self.loc[r1][0], self.loc[r2][0]),
                          "%s %s, %s, %s" % ("divu" if op == "udiv" else "remu",
                                             dd, a, b))
            return self._post_mask(pid, dd)
        if op in _ir.ICMPS:
            b = self._s(r2)
            if ai <= 1:
                self.emit("cmp", -1, (self.loc[r1][0], self.loc[r2][0]),
                          "cmp %s, %s" % (a, b))
                cc = {"icmpeq": "e", "icmpult": "b", "icmpslt": "l"}[op]
                self.emit("setcc", pid, (), "set%s %s" % (cc, _gpr_name(ai, pid, 8)))
            elif ai == 2:
                self.emit("cmp", -1, (self.loc[r1][0], self.loc[r2][0]),
                          "cmp %s, %s" % (a, b))
                cc = {"icmpeq": "eq", "icmpult": "lo", "icmpslt": "lt"}[op]
                self.emit("setcc", pid, (), "cset %s, %s" % (dd, cc))
            else:
                if op == "icmpeq":
                    self.emit("logic", pid, (self.loc[r1][0], self.loc[r2][0]),
                              "xor %s, %s, %s" % (dd, a, b))
                    self.emit("seq", pid, (pid,), "seqz %s, %s" % (dd, dd))
                else:
                    mn = "sltu" if op == "icmpult" else "slt"
                    self.emit("setcc", pid, (self.loc[r1][0], self.loc[r2][0]),
                              "%s %s, %s, %s" % (mn, dd, a, b))
            return True
        if op == "select":
            b, c = self._s(r2), self._s(r3)
            srcs = (self.loc[r1][0], self.loc[r2][0], self.loc[r3][0])
            if ai <= 1:
                self.emit("cmp", -1, (self.loc[r1][0],), "test %s, %s" % (a, a))
                self.emit("cmov", pid, srcs, "cmovne %s, %s" % (dd, b))
                self.emit("cmov", pid, srcs, "cmove %s, %s" % (dd, c))
            elif ai == 2:
                self.emit("cmp", -1, (self.loc[r1][0],), "cmp %s, #0" % a)
                self.emit("cmov", pid, srcs,
                          "csel %s, %s, %s, ne" % (dd, b, c))
            else:
                self.emit("seq", pid, (self.loc[r1][0],), "snez %s, %s" % (dd, a))
                self.emit("neg", pid, (pid,), "neg %s, %s" % (dd, dd))
                self.emit("logic", pid, (pid, self.loc[r2][0]),
                          "and %s, %s, %s" % (dd, dd, b))
                self.emit("andn", pid, (pid, self.loc[r3][0]),
                          "andn %s, %s, %s" % (dd, dd, c))
            return self._post_mask(pid, dd)
        self.codes.append("op_unsupported_by_arch")
        return False

    def _post_mask(self, pid: int, dd: str) -> bool:
        if self.mask:
            self.emit("logic", pid, (pid,), "%s %s, %s, %s" % (
                "and" if self.ai != 2 else "and", dd, dd,
                _heximm(self.ai, self.mask)))
        return True

    def _lower_shift(self, op, r1, amt, pid, dd, a) -> bool:
        ai, w = self.ai, self.width
        src = self.loc[r1][0]
        narrow = (ai == 2 and w < 32) or (ai == 3 and w < 64)
        if op in ("rotl", "rotr") and (narrow or ai == 3):
            k = amt if op == "rotl" else (w - amt) % w
            if k == 0:
                self.emit("movreg", pid, (src,), "%s %s, %s" % (
                    "mv" if ai == 3 else "mov", dd, a))
                return self._post_mask(pid, dd)
            mn_l = "slli" if ai == 3 else "lsl"
            mn_r = "srli" if ai == 3 else "lsr"
            self.emit("shift", pid, (src,), "%s %s, %s, %s" % (
                mn_l, dd, a, _imm(ai, k)))
            self.emit("shift", pid, (src,), "%s %s, %s, %s" % (
                mn_r, dd, a, _imm(ai, w - k)))
            self.emit("logic", pid, (pid,), "%s %s, %s, %s" % (
                "or" if ai == 3 else "orr", dd, dd, dd))
            return self._post_mask(pid, dd)
        if op == "ashr" and narrow:
            pad = (32 if ai == 2 else 64) - w
            self.emit("shift", pid, (src,), "%s %s, %s, %s" % (
                "sbfiz" if ai == 2 else "slli", dd, a, _imm(ai, pad)))
            self.emit("shift", pid, (pid,), "%s %s, %s, %s" % (
                "asr" if ai == 2 else "srai", dd, dd, _imm(ai, pad + amt)))
            return self._post_mask(pid, dd)
        if ai <= 1:
            mn = {"shl": "shl", "lshr": "shr", "ashr": "sar",
                  "rotl": "rol", "rotr": "ror"}[op]
            # x86 : dd <- a puis shift 2-opérandes (sinon a est perdue).
            self.emit("movreg", pid, (src,), "mov %s, %s" % (dd, a))
            self.emit("shift", pid, (src,), "%s %s, %d" % (mn, dd, amt))
            return True
        if ai == 2:
            mn = {"shl": "lsl", "lshr": "lsr", "ashr": "asr",
                  "rotl": "ror", "rotr": "ror"}[op]
            val = amt if op != "rotr" else (w - amt) % w
            self.emit("shift", pid, (src,), "%s %s, %s, #%d" % (mn, dd, a, val))
            return self._post_mask(pid, dd)
        mn = {"shl": "slli", "lshr": "srli", "ashr": "srai",
              "rotl": "slli", "rotr": "srli"}[op]
        self.emit("shift", pid, (src,), "%s %s, %s, %d" % (mn, dd, a, amt))
        return self._post_mask(pid, dd)

    def _lower_vec(self, op, r1, r2, r3, imm, d) -> bool:
        ai, w = self.ai, self.width
        L = self.lanes
        for lane in range(L):
            dd = self._s_dest(d, lane)
            a = self._s(r1, lane)
            if op in ("vadd32", "vsub32"):
                mn = ("vpaddd" if op == "vadd32" else "vpsubd") if ai <= 1 \
                    else ("add" if op == "vadd32" else "sub")
                b = self._s(r2, lane)
                txt = "%s %s, %s, %s" % (mn, dd, a, b) if ai <= 1 else \
                      "%s %s.4s, %s.4s, %s.4s" % (mn, dd, a, b)
                self.emit("valu", d[lane], (self.loc[r1][lane], self.loc[r2][lane]), txt)
            elif op in ("vxor128", "vxor256", "vxor512"):
                b = self._s(r2, lane)
                mn = "vpxor" if ai <= 1 else "eor"
                txt = "%s %s, %s, %s" % (mn, dd, a, b) if ai <= 1 else \
                      "%s %s.16b, %s.16b, %s.16b" % (mn, dd, a, b)
                self.emit("vlogic", d[lane], (self.loc[r1][lane], self.loc[r2][lane]), txt)
            elif op == "vshl32":
                amt = _ir.shift_amt((op, r1, r2, r3, imm), self.consts, self.n, w)
                mn = "vpslld" if ai <= 1 else "shl"
                txt = "%s %s, %s, %d" % (mn, dd, a, amt) if ai <= 1 else \
                      "%s %s.4s, %s.4s, #%d" % (mn, dd, a, amt)
                self.emit("vshift", d[lane], (self.loc[r1][lane],), txt)
            elif op == "vpshufb":
                b = self._s(r2, lane)
                mn = "vpshufb" if ai <= 1 else "tbl"
                txt = "%s %s, %s, %s" % (mn, dd, a, b) if ai <= 1 else \
                      "%s %s.16b, {%s.16b}, %s.16b" % (mn, dd, a, b)
                self.emit("shuffle", d[lane], (self.loc[r1][lane], self.loc[r2][lane]), txt)
            elif op == "pmaddwd":
                b = self._s(r2, lane)
                if ai <= 1:
                    self.emit("pmadd", d[lane], (self.loc[r1][lane], self.loc[r2][lane]),
                              "vpmaddwd %s, %s, %s" % (dd, a, b))
                else:
                    self.emit("pmadd", d[lane], (self.loc[r1][lane], self.loc[r2][lane]),
                              "smull %s.4s, %s.4h, %s.4h" % (dd, a, b))
                    self.emit("pmadd", d[lane], (d[lane], self.loc[r1][lane], self.loc[r2][lane]),
                              "smlal2 %s.4s, %s.8h, %s.8h" % (dd, a, b))
            elif op == "vpmovmskb":
                if ai <= 1:
                    self.emit("movmask", d[lane], (self.loc[r1][lane],),
                              "vpmovmskb %s, %s" % (dd, a))
                else:
                    self.emit("movmask", d[lane], (self.loc[r1][lane],),
                              "shrn %s.8b, %s.8h, #7" % (dd, a))
                    self.emit("movmask", d[lane], (d[lane],),
                              "uzp1 %s.16b, %s.16b, %s.16b" % (dd, dd, dd))
                    self.emit("movmask", d[lane], (d[lane],),
                              "umov w0, %s.d[0]" % dd)
            elif op == "lut3":
                if not self._lower_lut3(r1, r2, r3, imm, d, lane):
                    return False
            else:
                self.codes.append("op_unsupported_by_arch")
                return False
        return True

    def _s_dest(self, regs, lane: int) -> str:
        return _vreg_name(self.ai, regs[lane], lane, self.width)

    def _lower_lut3(self, r1, r2, r3, imm, d, lane) -> bool:
        ai = self.ai
        dd = self._s_dest(d, lane)
        a, b, c = self._s(r1, lane), self._s(r2, lane), self._s(r3, lane)
        pa, pb, pc = self.loc[r1][lane], self.loc[r2][lane], self.loc[r3][lane]
        if ai <= 1:
            self.emit("ternlog", d[lane], (pa, pb, pc),
                      "vpternlogd %s, %s, %s, %s" % (dd, a, b, _heximm(ai, imm)))
            return True
        if imm == 0x96:
            self.emit("ternlog", d[lane], (pa, pb, pc),
                      "eor3 %s.16b, %s.16b, %s.16b, %s.16b" % (dd, a, b, c))
            return True
        if imm == 0xCA:
            self.emit("ternlog", d[lane], (pa, pb, pc),
                      "bsl %s.16b, %s.16b, %s.16b, %s.16b" % (dd, dd, a, b))
            return True
        # Décomposition en minterms (bornée : 8 termes au plus).
        first = True
        for k in range(8):
            if not (imm >> k) & 1:
                continue
            parts = []
            for src, pid, bit in ((a, pa, (k >> 2) & 1),
                                  (b, pb, (k >> 1) & 1), (c, pc, k & 1)):
                if bit:
                    parts.append((src, pid))
                else:
                    self.emit("vnot", pid, (pid,),
                              "not %s.16b, %s.16b" % (src, src))
                    parts.append((src, pid))
            t0, p0 = parts[0]
            t1, p1 = parts[1]
            t2, p2 = parts[2]
            self.emit("vlogic", d[lane], (p0, p1),
                      "and %s.16b, %s.16b, %s.16b" % (dd, t0, t1))
            self.emit("vlogic", d[lane], (d[lane], p2),
                      "and %s.16b, %s.16b, %s.16b" % (dd, dd, t2))
            if not first:
                self.emit("vlogic", d[lane], (d[lane],),
                          "orr %s.16b, %s.16b, %s.16b" % (dd, dd, dd))
            first = False
        if first:
            self.emit("zero", d[lane], (), "eor %s.16b, %s.16b, %s.16b" % (dd, dd, dd))
        return True


# ─────────────────────────── Simulateur de pipeline ──────────────────────────
def _schedule(mops, ai: int, use_ports: bool) -> Tuple[int, List[int]]:
    """Ordonnancement liste + réservation de ports (entiers stricts)."""
    nports = NPORTS[ai]
    free = [0] * nports
    finish: Dict[int, int] = {}
    busy = [0] * nports
    total = 0
    for cls, dst, srcs, _txt in mops:
        lat, rt, mask, _e, _b = _table(ai, cls)
        ready = 0
        for s in srcs:
            f = finish.get(s, 0)
            if f > ready:
                ready = f
        ports = [p for p in range(nports) if (mask >> p) & 1]
        if not ports:
            ports = [0]
        t = ready
        if use_ports:
            while True:
                avail = [p for p in ports if free[p] <= t]
                if avail:
                    p = avail[0]
                    break
                t = min(free[p] for p in ports)
            free[p] = t + rt
            busy[p] += rt
        done = t + lat
        if dst >= 0:
            finish[dst] = done
        if done > total:
            total = done
    return total, busy


def _analyse(prog, consts, n_inputs, width, arch) -> Dict[str, Any]:
    if arch not in ARCHES:
        return {"ok": False, "codes": ["arch_unknown"], "arch": arch}
    ai = ARCHES.index(arch)
    be = _Backend(prog, consts, n_inputs, width, ai)
    if not be.run():
        return {"ok": False, "codes": list(be.codes) or ["lowering_failed"],
                "arch": arch, "width": width}
    cycles, busy = _schedule(be.mops, ai, True)
    crit, _ = _schedule(be.mops, ai, False)
    uops = len(be.mops)
    energy = sum(_table(ai, m[0])[3] for m in be.mops)
    nbytes = sum(_table(ai, m[0])[4] for m in be.mops)
    text = "\n".join(m[3] for m in be.mops)
    return {
        "ok": True, "codes": [], "arch": arch, "width": width,
        "cycles": cycles, "critical_path": crit, "uops": uops,
        "ipc_milli": (uops * 1000) // cycles if cycles else 0,
        "code_bytes": nbytes, "energy_pj": energy,
        "max_regs": be.max_regs, "spills": be.spills,
        "port_busy": busy, "asm_sha256": sha256_text(text),
        "ir_cost": _ir.prog_cost(prog), "asm": text,
        "engine": "python",
    }


# ─────────────────────────────── Noyau natif ─────────────────────────────────
_RUST_SRC = r'''// Aegis-bv Omega — jumeau uarch : backend SSA + mini-MCA (miroir Rust).
// JAMAIS une autorité : le Python de référence re-vérifie et désactive ce
// binaire au moindre écart. Tables et décisions STRICTEMENT identiques.
use std::io::{self, BufRead, Write};

const K:[u32;64]=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,
0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,
0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,
0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,
0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,
0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,
0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,
0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,
0xbef9a3f7,0xc67178f2];
fn sha256(msg:&[u8])->String{
    let mut h:[u32;8]=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,
                       0x9b05688c,0x1f83d9ab,0x5be0cd19];
    let mut d=msg.to_vec(); let bits=(msg.len() as u64).wrapping_mul(8);
    d.push(0x80); while d.len()%64!=56 {d.push(0);} d.extend_from_slice(&bits.to_be_bytes());
    for ch in d.chunks(64){
        let mut w=[0u32;64];
        for i in 0..16 {w[i]=u32::from_be_bytes([ch[4*i],ch[4*i+1],ch[4*i+2],ch[4*i+3]]);}
        for i in 16..64{let a=w[i-15];let b=w[i-2];
            let s0=a.rotate_right(7)^a.rotate_right(18)^(a>>3);
            let s1=b.rotate_right(17)^b.rotate_right(19)^(b>>10);
            w[i]=w[i-16].wrapping_add(s0).wrapping_add(w[i-7]).wrapping_add(s1);}
        let (mut a,mut b,mut c,mut dd,mut e,mut f,mut g,mut hh)=
            (h[0],h[1],h[2],h[3],h[4],h[5],h[6],h[7]);
        for i in 0..64{
            let s1=e.rotate_right(6)^e.rotate_right(11)^e.rotate_right(25);
            let ch2=(e&f)^((!e)&g);
            let t1=hh.wrapping_add(s1).wrapping_add(ch2).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0=a.rotate_right(2)^a.rotate_right(13)^a.rotate_right(22);
            let mj=(a&b)^(a&c)^(b&c); let t2=s0.wrapping_add(mj);
            hh=g;g=f;f=e;e=dd.wrapping_add(t1);dd=c;c=b;b=a;a=t1.wrapping_add(t2);}
        h[0]=h[0].wrapping_add(a);h[1]=h[1].wrapping_add(b);h[2]=h[2].wrapping_add(c);
        h[3]=h[3].wrapping_add(dd);h[4]=h[4].wrapping_add(e);h[5]=h[5].wrapping_add(f);
        h[6]=h[6].wrapping_add(g);h[7]=h[7].wrapping_add(hh);}
    let mut s=String::with_capacity(64);
    for v in h.iter(){s.push_str(&format!("{:08x}",v));} s
}
const NCLS:usize=29;
const BASE:[(u32,u32,u32,u32,u32);NCLS]=[
(1,1,0b001111,12,3),(1,1,0b001111,12,3),(1,1,0b001111,12,3),(1,1,0b000110,18,4),
(1,1,0b001111,14,4),(3,1,0b000010,90,4),(3,1,0b000010,110,4),(20,18,0b000010,900,4),
(20,18,0b000010,950,8),(1,1,0b001111,10,3),(1,1,0b001111,12,3),(1,1,0b001111,14,4),
(1,1,0b001111,10,7),(1,1,0b001111,8,3),(1,1,0b001111,6,3),(1,1,0b001111,30,4),
(1,1,0b001111,30,4),(1,1,0b000110,40,4),(1,1,0b001111,45,6),(1,1,0b000110,45,6),
(3,1,0b000011,120,5),(3,1,0b000011,90,4),(1,1,0b110000,60,5),(4,1,0b110000,70,5),
(1,1,0b001111,30,4),(1,1,0b001111,12,4),(1,1,0b001111,12,3),(1,1,0b001111,14,4),
(1,1,0b110000,35,6)];
const OV:&[(usize,usize,u32,u32,u32,u32,u32)]=&[
(1,0,1,1,0b00011111,12,3),(1,1,1,1,0b00011111,12,3),(1,2,1,1,0b00011111,12,3),
(1,3,1,1,0b00100010,18,4),(1,4,1,1,0b00011111,14,4),(1,9,1,1,0b00011111,10,3),
(1,10,1,1,0b00011111,12,3),(1,11,1,1,0b00011111,14,4),(1,12,1,1,0b00011111,10,7),
(1,13,1,1,0b00011111,8,3),(1,14,1,1,0b00011111,6,3),(1,25,1,1,0b00011111,12,4),
(1,26,1,1,0b00011111,12,3),(1,27,1,1,0b00011111,14,4),(1,15,1,1,0b00100011,30,4),
(1,16,1,1,0b00100011,30,4),(1,24,1,1,0b00100011,30,4),(1,17,1,1,0b00100010,40,4),
(1,18,1,1,0b00100011,45,6),(1,19,1,1,0b00100010,45,6),(1,20,3,1,0b00000011,120,5),
(1,21,3,1,0b00100011,90,4),(1,22,1,1,0b11000000,60,5),(1,23,4,1,0b11000000,70,5),
(1,28,1,1,0b11000000,35,6),
(2,0,1,1,0b00001111,12,4),(2,1,1,1,0b00001111,12,4),(2,2,1,1,0b00001111,12,4),
(2,3,1,1,0b00000011,18,4),(2,4,1,1,0b00001111,16,4),(2,5,3,1,0b00000010,80,4),
(2,6,3,1,0b00000010,95,4),(2,7,12,10,0b00000010,600,4),(2,8,13,11,0b00000010,650,8),
(2,9,1,1,0b00001111,10,4),(2,10,1,1,0b00001111,12,4),(2,11,1,1,0b00001111,14,4),
(2,12,1,1,0b00001111,10,4),(2,13,1,1,0b00001111,8,4),(2,14,1,1,0b00001111,6,4),
(2,25,1,1,0b00001111,12,4),(2,26,1,1,0b00001111,12,4),(2,27,1,1,0b00001111,14,4),
(2,15,1,1,0b11110000,26,4),(2,16,1,1,0b11110000,26,4),(2,24,1,1,0b11110000,26,4),
(2,17,1,1,0b11110000,34,4),(2,18,1,1,0b11110000,30,4),(2,19,2,1,0b11110000,40,4),
(2,20,3,1,0b11110000,110,4),(2,21,4,2,0b11110000,95,12),(2,22,1,1,0b00000011,55,4),
(2,23,4,1,0b00000011,65,4),(2,28,1,1,0b00000011,30,4),
(3,0,1,1,0b11,14,4),(3,1,1,1,0b11,14,4),(3,2,1,1,0b11,14,4),
(3,3,1,1,0b01,20,4),(3,4,1,1,0b11,16,4),(3,5,4,2,0b01,120,4),
(3,6,4,2,0b01,130,4),(3,7,34,34,0b01,1400,4),(3,8,34,34,0b01,1450,4),
(3,9,1,1,0b11,12,4),(3,10,1,1,0b11,14,4),(3,11,1,1,0b11,16,4),
(3,12,1,1,0b11,12,4),(3,13,1,1,0b11,10,4),(3,14,1,1,0b11,8,4),
(3,25,1,1,0b11,14,4),(3,26,1,1,0b11,14,4),(3,27,1,1,0b11,16,4),
(3,22,1,1,0b10,70,4),(3,23,3,1,0b10,80,4)];
fn tbl(ai:usize,c:usize)->(u32,u32,u32,u32,u32){
    for &(a,k,l,r,m,e,b) in OV.iter(){ if a==ai&&k==c {return (l,r,m,e,b);} }
    BASE[c]
}
const NPORTS:[usize;4]=[6,8,8,2];
const VBITS:[u32;4]=[256,512,128,0];
fn opid(s:&str)->i32{
    match s{"add"=>0,"sub"=>1,"mul"=>2,"xor"=>3,"and"=>4,"or"=>5,
    "udiv"=>6,"urem"=>7,"mulhu"=>8,"shl"=>9,"ashr"=>10,"lshr"=>11,
    "rotl"=>12,"rotr"=>13,"icmpeq"=>14,"icmpult"=>15,"icmpslt"=>16,
    "select"=>17,"vadd32"=>18,"vsub32"=>19,"vxor128"=>20,"vshl32"=>21,
    "vpshufb"=>22,"vxor256"=>23,"vxor512"=>24,"lut3"=>25,"pmaddwd"=>26,
    "vpmovmskb"=>27,_=>-1}
}
fn is_simd(o:i32)->bool{o>=18}
fn simd_ok(o:i32,w:u32)->bool{
    match o{18|19|21|25=>w==128||w==256||w==512,20=>w==128,23=>w==256,
            24=>w==512,22|26|27=>w==128,_=>false}
}
fn imm_shift(o:i32)->bool{(o>=9&&o<=13)||o==21}
fn arity3(o:i32)->bool{o==17||o==25}
fn arity1(o:i32)->bool{o==27}
fn gpr(ai:usize,p:usize,w:u32)->String{
    let x=[("rcx","cl","cx","ecx"),("rbx","bl","bx","ebx"),("rbp","bpl","bp","ebp"),
    ("rsi","sil","si","esi"),("rdi","dil","di","edi"),("r8","r8b","r8w","r8d"),
    ("r9","r9b","r9w","r9d"),("r10","r10b","r10w","r10d"),("r11","r11b","r11w","r11d"),
    ("r12","r12b","r12w","r12d"),("r13","r13b","r13w","r13d"),("r14","r14b","r14w","r14d")];
    let arm=["x0","x1","x2","x3","x4","x5","x6","x7","x8","x9","x10","x11","x12",
             "x13","x14","x15","x16","x17"];
    let rv=["a0","a1","a2","a3","a4","a5","a6","a7","t0","t1","t2","t3","t4","t5"];
    if ai<=1{ let t=x[p];
        match w{8=>t.1.to_string(),16=>t.2.to_string(),32=>t.3.to_string(),_=>t.0.to_string()} }
    else if ai==2{ if w==32 {format!("w{}",p)} else {arm[p].to_string()} }
    else { rv[p].to_string() }
}
fn vreg(ai:usize,p:usize,w:u32)->String{
    if ai==0{format!("ymm{}",p)} else if ai==1{format!("zmm{}",p)}
    else { if w>=128 {format!("v{}.16b",p)} else {format!("v{}",p)} }
}
fn raw(ai:usize,p:usize)->String{
    if ai<=1{ ["rcx","rbx","rbp","rsi","rdi","r8","r9","r10","r11","r12","r13","r14"][p].to_string() }
    else if ai==2{format!("x{}",p)}
    else {["a0","a1","a2","a3","a4","a5","a6","a7","t0","t1","t2","t3","t4","t5"][p].to_string()}
}
fn vraw(ai:usize,p:usize)->String{
    if ai==0{format!("ymm{}",p)} else if ai==1{format!("zmm{}",p)} else {format!("v{}",p)}
}
fn immf(ai:usize,v:i64)->String{ if ai==2{format!("#{}",v)} else {format!("{}",v)} }
fn hexf(ai:usize,v:u128)->String{ if ai==2{format!("#0x{:x}",v)} else {format!("0x{:x}",v)} }
fn ngpr(ai:usize)->usize{ if ai<=1{12} else if ai==2{18} else {14} }
fn nvreg(ai:usize)->usize{ if ai==0||ai==1{16} else if ai==2{32} else {0} }

struct Mop{cls:usize,dst:i32,srcs:Vec<i32>,txt:String}
struct Out{ok:bool,codes:Vec<String>,cycles:u32,crit:u32,uops:u32,ipc:u32,
           bytes:u32,energy:u32,maxr:u32,spills:u32,busy:Vec<u32>,sha:String}
fn fail(c:&str)->Out{Out{ok:false,codes:vec![c.to_string()],cycles:0,crit:0,uops:0,
    ipc:0,bytes:0,energy:0,maxr:0,spills:0,busy:vec![0;8],sha:String::new()}}

fn process(ai:usize,w:u32,n:usize,consts:&[u128],prog:&[(i32,i64,i64,i64,i64)])->Out{
    let vec=w>=128; let vb=VBITS[ai];
    let lanes:usize= if vec { if vb==0 {0} else {(((w+vb-1)/vb) as usize).max(1)} } else {1};
    if vec&&lanes==0 {return fail("width_unsupported_by_arch");}
    for &(o,a,b,c,_) in prog.iter(){
        if o<0 {return fail("op_unknown");}
        if is_simd(o){ if !vec||!simd_ok(o,w){return fail("op_unsupported_by_arch");} }
        else if vec {return fail("op_unsupported_by_arch");}
        if (o==6||o==7)&&w<32 {return fail("op_unsupported_at_width");}
        if o==8&&(w<32||vec){return fail("op_unsupported_at_width");}
        let _=(a,b,c);
    }
    let nb=n+consts.len(); let m=prog.len();
    if m==0 {return fail("prog_empty");}
    let mask:u128= if ai<=1 {0} else if ai==2 {if w<32 {(1u128<<w)-1} else {0}}
                   else {if w<64 {(1u128<<w)-1} else {0}};
    let reads0:Vec<Vec<usize>>=prog.iter().map(|&(o,a,b,c,_)|{
        if imm_shift(o){vec![a as usize]}
        else if arity3(o){vec![a as usize,b as usize,c as usize]}
        else if arity1(o){vec![a as usize]}
        else {vec![a as usize,b as usize]}}).collect();
    let mut uses=vec![0i32;nb+m+1];
    for rs in reads0.iter(){for &v in rs.iter(){uses[v]+=1;}}
    let fin=nb+m-1; uses[fin]+=1;
    let amt_of=|i:usize|->u32{ let p=prog[i]; let idx=p.2 as i64-n as i64;
        if idx<0||idx as usize>=consts.len(){0}
        else { let v=consts[idx as usize]; if p.0==21 {(v&31) as u32} else {(v&(w as u128-1)) as u32} } };
    let mut fuse=vec![-1i32;m];
    if !vec&&(w==32||w==64){
        for i in 0..m{ if prog[i].0!=9 {continue;}
            let a=amt_of(i); if a<1||a>3 {continue;}
            let d=nb+i; if uses[d]!=1 {continue;}
            for j in i+1..m{ if reads0[j].contains(&d){
                if prog[j].0==0&&reads0[j][0]!=reads0[j][1]{fuse[i]=j as i32;} break;} } } }
    let mut reads=reads0.clone();
    for i in 0..m{ if fuse[i]>=0{ let j=fuse[i] as usize; let d=nb+i;
        let a=prog[i].1 as usize;
        reads[j]=reads0[j].iter().map(|&v| if v==d {a} else {v}).collect();
        uses[d]=0; uses[a]+=1; } }
    let mut last=vec![-1i32;nb+m+1];
    for k in 0..m{ if fuse[k]>=0{continue;} for &v in reads[k].iter(){ if last[v]<k as i32{last[v]=k as i32;} } }
    last[fin]=m as i32;
    let mut mops:Vec<Mop>=Vec::new();
    let mut loc:Vec<Vec<i32>>=vec![Vec::new();nb+m+1];
    let mut slot:Vec<i32>=vec![-1;nb+m+1];
    let mut fs:Vec<i32>=(0..ngpr(ai) as i32).collect();
    let mut fv:Vec<i32>=(0..nvreg(ai) as i32).map(|k|100+k).collect();
    let mut nslots=0i32; let mut spills=0u32; let mut maxr=0u32;
    let rn=|p:i32|->String{ if p>=100 {vraw(ai,(p-100) as usize)} else {raw(ai,p as usize)} };
    macro_rules! pool { () => { if vec {&mut fv} else {&mut fs} } }
    macro_rules! emit { ($c:expr,$d:expr,$s:expr,$t:expr) => {
        mops.push(Mop{cls:$c,dst:$d,srcs:$s,txt:$t}); } }
    fn spill_txt(ai:usize,store:bool,_reg:i32,off:i32,name:String)->String{
        if ai<=1{ if store {format!("mov qword ptr [rsp + {}], {}",off,name)}
                  else {format!("mov {}, qword ptr [rsp + {}]",name,off)} }
        else if ai==2{ if store {format!("str {}, [sp, #{}]",name,off)}
                       else {format!("ldr {}, [sp, #{}]",name,off)} }
        else { if store {format!("sd {}, {}(sp)",name,off)}
               else {format!("ld {}, {}(sp)",name,off)} }
    }
    // release / take / spill : closures inline via macro (emprunts disjoints)
    macro_rules! release { ($v:expr) => {{ let regs=loc[$v].clone(); loc[$v].clear();
        for r in regs{ let p=pool!(); p.push(r); p.sort(); } }} }
    macro_rules! take { ($cnt:expr) => {{ let p=pool!();
        if p.len()>=$cnt { let mut g=Vec::new(); for _ in 0..$cnt {g.push(p.remove(0));} Some(g) }
        else {None} }} }
    macro_rules! spill_one { ($avoid:expr) => {{
        let mut best:i32=-1; let mut bk:(i32,i32)=(0,0); let av:&Vec<usize>=$avoid;
        for v in 0..loc.len(){ if loc[v].is_empty(){continue;}
            if av.contains(&v){continue;}
            if (loc[v][0]>=100)!=vec {continue;}
            let k=(-last[v],v as i32);
            if best<0||k<bk {best=v as i32;bk=k;} }
        if best<0 {false} else { let v=best as usize; let regs=loc[v].clone();
            let off=nslots*8; nslots+=1; slot[v]=off;
            for r in regs{ let nm=if r>=100 {vraw(ai,(r-100) as usize)} else {gpr(ai,r as usize,64)};
                emit!(22,-1,vec![r],spill_txt(ai,true,r,off,nm)); }
            release!(v); spills+=1; true } }} }
    macro_rules! alloc { ($v:expr,$cnt:expr,$av:expr) => {{
        let mut got=take!($cnt);
        while got.is_none(){ let mut av=$av.clone(); av.push($v);
            if !spill_one!(&av) {return fail("register_pool_exhausted");}
            got=take!($cnt); }
        let g=got.unwrap(); loc[$v]=g.clone();
        let live=loc.iter().filter(|x|!x.is_empty()).count() as u32;
        if live>maxr{maxr=live;} g }} }
    let sn=|loc:&Vec<Vec<i32>>,v:usize,lane:usize|->String{
        let regs=&loc[v]; let p=regs[if lane<regs.len(){lane}else{0}];
        if vec {vreg(ai,(p-100) as usize,w)} else {gpr(ai,p as usize,w)} };
    // entrées ABI : matérialisation LAZY dans la boucle des opérandes
    // (miroir exact de _ensure() côté Python — parité natif/référence).
    let argnm=|v:usize|->&'static str{
        if ai<=1{if v==0{"rdi"}else{"rsi"}}
        else if ai==2{if v==0{"x0"}else{"x1"}}
        else {if v==0{"a0"}else{"a1"}}};
    let mut _cur=0usize;
    for i in 0..m{
        if fuse[i]>=0 {continue;}
        _cur=i;
        let (o,r1,r2,r3,_im)=prog[i];
        let need=reads[i].clone();
        // matérialisation des opérandes
        for &v in need.iter(){
            if !loc[v].is_empty(){continue;}
            if slot[v]>=0{ let g=alloc!(v,lanes,need);
                for r in g{ let nm=if r>=100{vraw(ai,(r-100) as usize)}else{gpr(ai,r as usize,64)};
                    emit!(23,r,vec![],spill_txt(ai,false,r,slot[v],nm)); }
                slot[v]=-1; continue; }
            if v<n {
                if !vec {
                    let nm=argnm(v as usize); let p=pool!(); let mut found=-1i32;
                    for &k in p.iter(){ if rn(k)==nm {found=k;break;} }
                    if found<0 {return fail("abi_register_unavailable");}
                    p.retain(|&k|k!=found); loc[v]=vec![found]; continue; }
                let g=alloc!(v,lanes,need);
                for r in g{ let anm=argnm(v as usize);
                    let txt=if ai<=1{format!("vmovq xmm{}, {}", (r-100) as usize, anm)}
                            else {format!("fmov {}, {}", vraw(ai,(r-100) as usize), anm)};
                    emit!(13,r,vec![],txt); }
                continue; }
            if v<nb { let val=consts[v-n]&((1u128<<w)-1); let g=alloc!(v,lanes,need);
                for (lane,&r) in g.iter().enumerate(){
                    if vec{ let piece=(val>>((vb as usize*lane) as u32))&((1u128<<vb)-1);
                        emit!(28,r,vec![],format!("{} {}, {}",
                            if ai<=1{"vmovdqa"}else{"ldr"},rn(r),hexf(ai,piece))); }
                    else{ emit!(12,r,vec![],format!("{} {}, {}",
                            if ai==3{"li"}else{"mov"},gpr(ai,r as usize,w),immf(ai,val as i64))); } }
                continue; }
            return fail("value_not_defined");
        }
        let d=alloc!(nb+i,lanes,need);
        let dd=if vec{vreg(ai,(d[0]-100) as usize,w)}else{gpr(ai,d[0] as usize,w)};
        // r1 peut être la dest d'un shift fusionné (loc vide) : ne pas
        // déréférencer sn() sur le chemin de fusion add (parité avec Python).
        let fused_here=!vec&&o==0&&fuse.iter().any(|&j|j==i as i32);
        let a=if fused_here{String::new()}else{sn(&loc,r1 as usize,0)};
        let amt=if imm_shift(o){amt_of(i)}else{0};
        if !vec{
            if (o==1||o==3)&&r1==r2{
                let mn=if ai==2{"eor"}else{"xor"};
                if ai<=1{ emit!(14,d[0],vec![],format!("{} {}, {}",mn,dd,dd)); }
                else{ emit!(14,d[0],vec![],format!("{} {}, {}, {}",mn,dd,a,a)); }
            } else if fuse.iter().any(|&j|j==i as i32)&&o==0{
                let k=fuse.iter().position(|&j|j==i as i32).unwrap();
                let sv=prog[k].1 as usize; let kk=amt_of(k);
                let fd=nb+k; let other=if r1 as usize==fd {r2 as usize} else {r1 as usize};
                let bs=sn(&loc,sv,0); let bo=sn(&loc,other,0);
                let srcs=vec![loc[sv][0],loc[other][0]];
                if ai<=1{ emit!(4,d[0],srcs,format!("lea {}, [{} + {}*{}]",
                        gpr(ai,d[0] as usize,64),gpr(ai,loc[sv][0] as usize,64),
                        gpr(ai,loc[other][0] as usize,64),1i64<<kk)); }
                else if ai==2{ emit!(4,d[0],srcs,format!("add {}, {}, {}, lsl #{}",dd,bo,bs,kk)); }
                else { emit!(4,d[0],srcs,format!("sh{}add {}, {}, {}",kk,dd,bs,bo)); }
                if mask!=0{ emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask))); }
            } else if o<=5&&o!=2{
                let b=sn(&loc,r2 as usize,0);
                let cls=if o==0{0}else if o==1{1}else{2};
                let mn=match (ai,o){(2,3)=>"eor",(2,5)=>"orr",(_,0)=>"add",(_,1)=>"sub",
                                    (_,3)=>"xor",(_,4)=>"and",_=>"or"};
                let srcs=vec![loc[r1 as usize][0],loc[r2 as usize][0]];
                if ai<=1{ emit!(13,d[0],vec![srcs[0]],format!("mov {}, {}",dd,a));
                    emit!(cls,d[0],srcs,format!("{} {}, {}",mn,dd,b)); }
                else { emit!(cls,d[0],srcs,format!("{} {}, {}, {}",mn,dd,a,b)); }
                if mask!=0{ emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask))); }
            } else if o==2{
                let b=sn(&loc,r2 as usize,0);
                let srcs=vec![loc[r1 as usize][0],loc[r2 as usize][0]];
                if ai<=1{ emit!(13,d[0],vec![srcs[0]],format!("mov {}, {}",dd,a));
                    emit!(5,d[0],srcs,format!("imul {}, {}",dd,b)); }
                else { emit!(5,d[0],srcs,format!("mul {}, {}, {}",dd,a,b)); }
                if mask!=0{ emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask))); }
            } else if o==8{
                let b=sn(&loc,r2 as usize,0);
                let srcs=vec![loc[r1 as usize][0],loc[r2 as usize][0]];
                if ai<=1{ emit!(6,d[0],srcs,format!("mulx {}, {}, {}",
                    gpr(ai,d[0] as usize,64),gpr(ai,loc[r1 as usize][0] as usize,64),
                    gpr(ai,loc[r2 as usize][0] as usize,64))); }
                else if ai==2{ emit!(6,d[0],srcs,format!("umulh {}, {}, {}",dd,a,b)); }
                else { emit!(6,d[0],srcs,format!("mulhu {}, {}, {}",dd,a,b));
                    if w==32{ emit!(3,d[0],vec![d[0]],format!("srli {}, {}, 32",dd,dd)); } }
                if mask!=0{ emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask))); }
            } else if o==6||o==7{
                let b=sn(&loc,r2 as usize,0); let cls=if o==6{7}else{8};
                let srcs=vec![loc[r1 as usize][0],loc[r2 as usize][0]];
                if ai<=1{ emit!(cls,d[0],srcs,format!("div {}",dd)); }
                else if ai==2{ emit!(cls,d[0],srcs,format!("udiv {}, {}, {}",dd,a,b));
                    if o==7{ emit!(8,d[0],vec![d[0],loc[r2 as usize][0]],
                        format!("msub {}, {}, {}, {}",dd,dd,b,a)); } }
                else { emit!(cls,d[0],srcs,format!("{} {}, {}, {}",
                    if o==6{"divu"}else{"remu"},dd,a,b)); }
                if mask!=0{ emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask))); }
            } else if o>=9&&o<=13{
                let src=loc[r1 as usize][0];
                let narrow=(ai==2&&w<32)||(ai==3&&w<64);
                let rot=o==12||o==13;
                if rot&&(narrow||ai==3){
                    let k=if o==12{amt}else{(w-amt)%w};
                    if k==0{ emit!(13,d[0],vec![src],format!("{} {}, {}",
                            if ai==3{"mv"}else{"mov"},dd,a));
                        if mask!=0{emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask)));} }
                    else{ let ml=if ai==3{"slli"}else{"lsl"}; let mr=if ai==3{"srli"}else{"lsr"};
                        emit!(3,d[0],vec![src],format!("{} {}, {}, {}",ml,dd,a,immf(ai,k as i64)));
                        emit!(3,d[0],vec![src],format!("{} {}, {}, {}",mr,dd,a,immf(ai,(w-k) as i64)));
                        emit!(2,d[0],vec![d[0]],format!("{} {}, {}, {}",
                            if ai==3{"or"}else{"orr"},dd,dd,dd));
                        if mask!=0{emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask)));} }
                } else if o==10&&narrow{
                    let pad=(if ai==2{32}else{64})-w;
                    emit!(3,d[0],vec![src],format!("{} {}, {}, {}",
                        if ai==2{"sbfiz"}else{"slli"},dd,a,immf(ai,pad as i64)));
                    emit!(3,d[0],vec![d[0]],format!("{} {}, {}, {}",
                        if ai==2{"asr"}else{"srai"},dd,dd,immf(ai,(pad+amt) as i64)));
                    if mask!=0{emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask)));}
                } else if ai<=1{
                    let mn=match o{9=>"shl",11=>"shr",10=>"sar",12=>"rol",_=>"ror"};
                    emit!(13,d[0],vec![src],format!("mov {}, {}",dd,a));
                    emit!(3,d[0],vec![src],format!("{} {}, {}",mn,dd,amt));
                } else if ai==2{
                    let mn=match o{9=>"lsl",11=>"lsr",10=>"asr",_=>"ror"};
                    let val=if o==13{(w-amt)%w}else{amt};
                    emit!(3,d[0],vec![src],format!("{} {}, {}, #{}",mn,dd,a,val));
                    if mask!=0{emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask)));}
                } else {
                    let mn=match o{9=>"slli",11=>"srli",10=>"srai",12=>"slli",_=>"srli"};
                    emit!(3,d[0],vec![src],format!("{} {}, {}, {}",mn,dd,a,amt));
                    if mask!=0{emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask)));}
                }
            } else if o>=14&&o<=16{
                let b=sn(&loc,r2 as usize,0);
                let srcs=vec![loc[r1 as usize][0],loc[r2 as usize][0]];
                if ai<=1{ emit!(9,-1,srcs,format!("cmp {}, {}",a,b));
                    let cc=match o{14=>"e",15=>"b",_=>"l"};
                    emit!(10,d[0],vec![],format!("set{} {}",cc,gpr(ai,d[0] as usize,8))); }
                else if ai==2{ emit!(9,-1,srcs,format!("cmp {}, {}",a,b));
                    let cc=match o{14=>"eq",15=>"lo",_=>"lt"};
                    emit!(10,d[0],vec![],format!("cset {}, {}",dd,cc)); }
                else if o==14{ emit!(2,d[0],srcs,format!("xor {}, {}, {}",dd,a,b));
                    emit!(25,d[0],vec![d[0]],format!("seqz {}, {}",dd,dd)); }
                else { emit!(10,d[0],srcs,format!("{} {}, {}, {}",
                    if o==15{"sltu"}else{"slt"},dd,a,b)); }
            } else if o==17{
                let b=sn(&loc,r2 as usize,0); let c=sn(&loc,r3 as usize,0);
                let srcs=vec![loc[r1 as usize][0],loc[r2 as usize][0],loc[r3 as usize][0]];
                if ai<=1{ emit!(9,-1,vec![loc[r1 as usize][0]],format!("test {}, {}",a,a));
                    emit!(11,d[0],srcs.clone(),format!("cmovne {}, {}",dd,b));
                    emit!(11,d[0],srcs,format!("cmove {}, {}",dd,c)); }
                else if ai==2{ emit!(9,-1,vec![loc[r1 as usize][0]],format!("cmp {}, #0",a));
                    emit!(11,d[0],srcs,format!("csel {}, {}, {}, ne",dd,b,c)); }
                else { emit!(25,d[0],vec![loc[r1 as usize][0]],format!("snez {}, {}",dd,a));
                    emit!(26,d[0],vec![d[0]],format!("neg {}, {}",dd,dd));
                    emit!(2,d[0],vec![d[0],loc[r2 as usize][0]],format!("and {}, {}, {}",dd,dd,b));
                    emit!(27,d[0],vec![d[0],loc[r3 as usize][0]],format!("andn {}, {}, {}",dd,dd,c)); }
                if mask!=0{ emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask))); }
            } else { return fail("op_unsupported_by_arch"); }
        } else {
            for lane in 0..lanes{
                let dl=vreg(ai,(d[lane]-100) as usize,w);
                let al=sn(&loc,r1 as usize,lane);
                let p1=loc[r1 as usize][lane];
                if o==18||o==19{
                    let bl=sn(&loc,r2 as usize,lane); let p2=loc[r2 as usize][lane];
                    if ai<=1{ emit!(15,d[lane],vec![p1,p2],format!("{} {}, {}, {}",
                        if o==18{"vpaddd"}else{"vpsubd"},dl,al,bl)); }
                    else{ emit!(15,d[lane],vec![p1,p2],format!("{} {}.4s, {}.4s, {}.4s",
                        if o==18{"add"}else{"sub"},dl,al,bl)); }
                } else if o==20||o==23||o==24{
                    let bl=sn(&loc,r2 as usize,lane); let p2=loc[r2 as usize][lane];
                    if ai<=1{ emit!(16,d[lane],vec![p1,p2],format!("vpxor {}, {}, {}",dl,al,bl)); }
                    else{ emit!(16,d[lane],vec![p1,p2],format!("eor {}.16b, {}.16b, {}.16b",dl,al,bl)); }
                } else if o==21{
                    if ai<=1{ emit!(17,d[lane],vec![p1],format!("vpslld {}, {}, {}",dl,al,amt)); }
                    else{ emit!(17,d[lane],vec![p1],format!("shl {}.4s, {}.4s, #{}",dl,al,amt)); }
                } else if o==22{
                    let bl=sn(&loc,r2 as usize,lane); let p2=loc[r2 as usize][lane];
                    if ai<=1{ emit!(19,d[lane],vec![p1,p2],format!("vpshufb {}, {}, {}",dl,al,bl)); }
                    else{ emit!(19,d[lane],vec![p1,p2],format!("tbl {}.16b, {{{}.16b}}, {}.16b",dl,al,bl)); }
                } else if o==26{
                    let bl=sn(&loc,r2 as usize,lane); let p2=loc[r2 as usize][lane];
                    if ai<=1{ emit!(20,d[lane],vec![p1,p2],format!("vpmaddwd {}, {}, {}",dl,al,bl)); }
                    else{ emit!(20,d[lane],vec![p1,p2],format!("smull {}.4s, {}.4h, {}.4h",dl,al,bl));
                        emit!(20,d[lane],vec![d[lane],p1,p2],format!("smlal2 {}.4s, {}.8h, {}.8h",dl,al,bl)); }
                } else if o==27{
                    if ai<=1{ emit!(21,d[lane],vec![p1],format!("vpmovmskb {}, {}",dl,al)); }
                    else{ emit!(21,d[lane],vec![p1],format!("shrn {}.8b, {}.8h, #7",dl,al));
                        emit!(21,d[lane],vec![d[lane]],format!("uzp1 {}.16b, {}.16b, {}.16b",dl,dl,dl));
                        emit!(21,d[lane],vec![d[lane]],format!("umov w0, {}.d[0]",dl)); }
                } else if o==25{
                    let bl=sn(&loc,r2 as usize,lane); let cl=sn(&loc,r3 as usize,lane);
                    let p2=loc[r2 as usize][lane]; let p3=loc[r3 as usize][lane];
                    let iv=prog[i].4 as u32;
                    if ai<=1{ emit!(18,d[lane],vec![p1,p2,p3],
                        format!("vpternlogd {}, {}, {}, {}",dl,al,bl,hexf(ai,iv as u128))); }
                    else if iv==0x96{ emit!(18,d[lane],vec![p1,p2,p3],
                        format!("eor3 {}.16b, {}.16b, {}.16b, {}.16b",dl,al,bl,cl)); }
                    else if iv==0xCA{ emit!(18,d[lane],vec![p1,p2,p3],
                        format!("bsl {}.16b, {}.16b, {}.16b, {}.16b",dl,dl,al,bl)); }
                    else{ let mut first=true;
                        for k in 0..8u32{ if (iv>>k)&1==0 {continue;}
                            let mut parts:Vec<(String,i32)>=Vec::new();
                            for (s,p,bit) in [(al.clone(),p1,(k>>2)&1),(bl.clone(),p2,(k>>1)&1),(cl.clone(),p3,k&1)]{
                                if bit==1 {parts.push((s,p));}
                                else{ emit!(24,p,vec![p],format!("not {}.16b, {}.16b",s,s)); parts.push((s,p)); } }
                            emit!(16,d[lane],vec![parts[0].1,parts[1].1],
                                format!("and {}.16b, {}.16b, {}.16b",dl,parts[0].0,parts[1].0));
                            emit!(16,d[lane],vec![d[lane],parts[2].1],
                                format!("and {}.16b, {}.16b, {}.16b",dl,dl,parts[2].0));
                            if !first{ emit!(16,d[lane],vec![d[lane]],
                                format!("orr {}.16b, {}.16b, {}.16b",dl,dl,dl)); }
                            first=false; }
                        if first{ emit!(14,d[lane],vec![],format!("eor {}.16b, {}.16b, {}.16b",dl,dl,dl)); } }
                } else { return fail("op_unsupported_by_arch"); }
            }
        }
        for &v in reads[i].iter(){
            if last[v]==i as i32 { release!(v); }
        }
    }
    let sched=|ports:bool|->(u32,Vec<u32>){
        let np=NPORTS[ai]; let mut free=vec![0u32;np]; let mut busy=vec![0u32;np];
        let mut fin:Vec<(i32,u32)>=Vec::new(); let mut total=0u32;
        for mo in mops.iter(){
            let (lat,rt,mask,_,_)=tbl(ai,mo.cls);
            let mut ready=0u32;
            for &s in mo.srcs.iter(){ for &(p,c) in fin.iter(){ if p==s&&c>ready{ready=c;} } }
            let ps:Vec<usize>=(0..np).filter(|&p|(mask>>p)&1!=0).collect();
            let ps=if ps.is_empty(){vec![0usize]}else{ps};
            let mut t=ready;
            if ports{ loop{ let av:Vec<usize>=ps.iter().cloned().filter(|&p|free[p]<=t).collect();
                    if !av.is_empty(){ let p=av[0]; free[p]=t+rt; busy[p]+=rt; break; }
                    t=ps.iter().map(|&p|free[p]).min().unwrap(); } }
            let done=t+lat;
            if mo.dst>=0{ fin.retain(|&(p,_)|p!=mo.dst); fin.push((mo.dst,done)); }
            if done>total{total=done;}
        }
        (total,busy)
    };
    let (cycles,busy)=sched(true); let (crit,_)=sched(false);
    let uops=mops.len() as u32;
    let energy:u32=mops.iter().map(|mo|tbl(ai,mo.cls).3).sum();
    let bytes:u32=mops.iter().map(|mo|tbl(ai,mo.cls).4).sum();
    let text=mops.iter().map(|mo|mo.txt.clone()).collect::<Vec<String>>().join("\n");
    let mut bz=vec![0u32;8]; for k in 0..busy.len().min(8){bz[k]=busy[k];}
    Out{ok:true,codes:Vec::new(),cycles,crit,uops,
        ipc:if cycles>0{uops*1000/cycles}else{0},bytes,energy,
        maxr:maxr,spills,busy:bz,sha:sha256(text.as_bytes())}
}

fn line_out(o:&Out)->String{
    let codes=if o.codes.is_empty(){"-".to_string()}else{o.codes.join(",")};
    let busy=o.busy.iter().map(|v|v.to_string()).collect::<Vec<String>>().join(",");
    format!("R\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
        if o.ok{1}else{0},codes,o.cycles,o.crit,o.uops,o.ipc,o.bytes,o.energy,
        o.maxr,o.spills,busy,if o.sha.is_empty(){"-"}else{&o.sha})
}
fn handle(l:&str)->String{
    let f:Vec<&str>=l.split('\t').collect();
    if f.len()!=6||f[0]!="V"{return line_out(&fail("request_invalid"));}
    let ai:usize=match f[1].parse(){Ok(v)=>v,Err(_)=>return line_out(&fail("arch_unknown"))};
    if ai>3{return line_out(&fail("arch_unknown"));}
    let w:u32=match f[2].parse(){Ok(v)=>v,Err(_)=>return line_out(&fail("width_invalid"))};
    if ![8u32,16,32,64,128,256,512].contains(&w){return line_out(&fail("width_invalid"));}
    let n:usize=match f[3].parse(){Ok(v)=>v,Err(_)=>return line_out(&fail("n_inputs_range"))};
    if n<1||n>2{return line_out(&fail("n_inputs_range"));}
    let mut cs:Vec<u128>=Vec::new();
    if f[4]!="-"&&!f[4].is_empty(){ for t in f[4].split(','){
        match t.parse::<u128>(){Ok(v)=>cs.push(v),Err(_)=>{return line_out(&fail("const_type"));}} } }
    let mut pr:Vec<(i32,i64,i64,i64,i64)>=Vec::new();
    if f[5]=="-"||f[5].is_empty(){return line_out(&fail("prog_empty"));}
    for part in f[5].split(';'){ if part.is_empty(){continue;}
        let (nm,rest)=match part.split_once(':'){Some(x)=>x,None=>return line_out(&fail("inst_arity"))};
        let fl:Vec<&str>=rest.split(',').collect();
        if fl.len()!=4{return line_out(&fail("inst_arity"));}
        let o=opid(nm);
        let mut v=[0i64;4];
        for k in 0..4{ v[k]=match fl[k].parse::<i64>(){Ok(x)=>x,Err(_)=>return line_out(&fail("reg_type"))}; }
        pr.push((o,v[0],v[1],v[2],v[3])); }
    line_out(&process(ai,w,n,&cs,&pr))
}
fn main(){
    let stdin=io::stdin(); let stdout=io::stdout(); let mut out=stdout.lock();
    let mut lines=stdin.lock().lines();
    while let Some(Ok(l))=lines.next(){
        let l=l.trim_end_matches('\r').to_string();
        if l.is_empty(){continue;}
        if l=="Q"{break;}
        if l=="P"{let _=writeln!(out,"PONG");let _=out.flush();continue;}
        let h:Vec<&str>=l.split('\t').collect();
        if h[0]=="B"&&h.len()==2{
            let cnt:usize=h[1].parse().unwrap_or(0);
            let mut jobs:Vec<String>=Vec::with_capacity(cnt);
            for _ in 0..cnt{ match lines.next(){Some(Ok(x))=>jobs.push(x),_=>break} }
            let res:Vec<String>=if jobs.len()>1{
                let nt=std::thread::available_parallelism().map(|v|v.get()).unwrap_or(1)
                        .min(jobs.len()).min(16);
                let chunk=(jobs.len()+nt-1)/nt; let mut acc:Vec<Vec<String>>=Vec::new();
                std::thread::scope(|sc|{ let mut hs=Vec::new();
                    for part in jobs.chunks(chunk.max(1)){
                        hs.push(sc.spawn(move||part.iter().map(|j|handle(j)).collect::<Vec<String>>())); }
                    for x in hs{acc.push(x.join().unwrap_or_default());} });
                acc.into_iter().flatten().collect()
            } else { jobs.iter().map(|j|handle(j)).collect() };
            for r in res{let _=writeln!(out,"{}",r);} let _=out.flush(); continue;
        }
        let _=writeln!(out,"{}",handle(&l)); let _=out.flush();
    }
}
'''

_lock = threading.RLock()
_state: Dict[str, Any] = {"bin": None, "disabled": False, "codes": []}


def disable_native(reason: str = "manual") -> None:
    """Désactive définitivement le noyau natif (fail-soft)."""
    with _lock:
        _state["disabled"] = True
        _state["bin"] = None
        code = "native_disabled:" + reason
        if code not in _state["codes"]:
            _state["codes"].append(code)


def compile_native(force: bool = False) -> Optional[str]:
    """Compile le noyau à la volée ; None si rustc absent ou échec."""
    with _lock:
        if _state["disabled"] and not force:
            return None
        if _state["bin"] and not force:
            return _state["bin"]
        if shutil.which("rustc") is None:
            disable_native("rustc_missing")
            return None
        stamp = sha256_text(_RUST_SRC + "\x00" + "\x00".join(_FLAGS))[:16]
        try:
            os.makedirs(_BUILD_DIR, exist_ok=True)
            binary = _BIN + (".exe" if os.name == "nt" else "")
            if not force and os.path.exists(binary) and os.path.exists(_STAMP):
                with open(_STAMP, "r", encoding="utf-8") as fh:
                    if fh.read().strip() == stamp:
                        _state["bin"] = binary
                        return binary
            with open(_SRC, "w", encoding="utf-8") as fh:
                fh.write(_RUST_SRC)
            fd, tmp = tempfile.mkstemp(prefix="uarch_", dir=_BUILD_DIR)
            os.close(fd)
            os.unlink(tmp)
            proc = subprocess.run(["rustc", *_FLAGS, "-o", tmp, _SRC],
                                  capture_output=True, text=True, timeout=900)
            if proc.returncode != 0:
                if os.path.exists(tmp):
                    os.unlink(tmp)
                disable_native("compile_failed")
                return None
            os.replace(tmp, binary)
            with open(_STAMP, "w", encoding="utf-8") as fh:
                fh.write(stamp)
            _state["disabled"] = False
            _state["bin"] = binary
            return binary
        except (OSError, subprocess.SubprocessError):
            disable_native("compile_error")
            return None


def native_available() -> bool:
    """Vrai si le noyau natif est opérationnel."""
    return compile_native() is not None


def _request(item, arch) -> Optional[str]:
    prog, consts, n, width = item
    if arch not in ARCHES:
        return None
    try:
        parts = []
        for p in prog:
            if len(p) != 5 or not isinstance(p[0], str):
                return None
            parts.append("%s:%d,%d,%d,%d" % (p[0], p[1], p[2], p[3], p[4]))
        cs = ",".join(str(int(c)) for c in consts) if consts else "-"
        return "V\t%d\t%d\t%d\t%s\t%s" % (
            ARCHES.index(arch), width, n, cs, ";".join(parts) or "-")
    except (TypeError, ValueError, IndexError):
        return None


def _native_batch(binary: str, reqs: Sequence[str],
                  timeout: float = 180.0) -> Optional[List[str]]:
    payload = "B\t%d\n" % len(reqs) + "\n".join(reqs) + "\nQ\n"
    try:
        proc = subprocess.run([binary], input=payload, capture_output=True,
                              text=True, timeout=timeout)
    except (OSError, subprocess.SubprocessError):
        return None
    if proc.returncode != 0:
        return None
    lines = [l for l in (proc.stdout or "").splitlines() if l.startswith("R\t")]
    return lines if len(lines) == len(reqs) else None


def _parse_line(line: str, arch: str, width: int) -> Optional[Dict[str, Any]]:
    f = line.split("\t")
    # Protocole 13 champs : R ok codes cycles crit uops ipc bytes energy
    # maxr spills busy sha (aligné sur line_out() côté Rust).
    if len(f) != 13:
        return None
    try:
        busy = [int(v) for v in f[11].split(",")]
        return {"ok": f[1] == "1",
                "codes": [] if f[2] == "-" else f[2].split(","),
                "arch": arch, "width": width,
                "cycles": int(f[3]), "critical_path": int(f[4]),
                "uops": int(f[5]), "ipc_milli": int(f[6]),
                "code_bytes": int(f[7]), "energy_pj": int(f[8]),
                "max_regs": int(f[9]), "spills": int(f[10]),
                "port_busy": busy,
                "asm_sha256": None if f[12] == "-" else f[12],
                "engine": "native"}
    except ValueError:
        return None


def evaluate(prog, consts, n_inputs, width=64, arch=DEFAULT_ARCH,
             *, use_native: bool = True) -> Dict[str, Any]:
    """Évalue un programme IR : métriques ENTIÈRES + listing d'abaissement.

    Le Python est la référence ; le natif n'est accepté que s'il concorde
    EXACTEMENT sur les entiers et le SHA du listing (sinon repli + désactivation).
    """
    ref = _analyse(prog, consts, n_inputs, width, arch)
    if not use_native or not ref["ok"]:
        return ref
    binary = compile_native()
    req = _request((prog, consts, n_inputs, width), arch)
    if binary is None or req is None:
        return ref
    lines = _native_batch(binary, [req])
    if lines is None:
        disable_native("batch_failed")
        return ref
    f = lines[0].split("\t")
    if len(f) != 13:
        disable_native("protocol_mismatch")
        return ref
    try:
        got = (int(f[3]), int(f[4]), int(f[5]), int(f[6]), int(f[7]),
               int(f[8]), int(f[9]))
    except ValueError:
        disable_native("protocol_mismatch")
        return ref
    want = (ref["cycles"], ref["critical_path"], ref["uops"],
            ref["ipc_milli"], ref["code_bytes"], ref["energy_pj"],
            ref["max_regs"])
    if got != want or f[12] != ref["asm_sha256"] or \
            [int(v) for v in f[11].split(",")] != (ref["port_busy"] + [0] * 8)[:8]:
        disable_native("reference_mismatch")
        return ref
    out = dict(ref)
    out["engine"] = "native+python"
    return out


def evaluate_bulk(items: Sequence[Tuple[Any, Any, int, int]], *,
                  arch=DEFAULT_ARCH, threads: Optional[int] = None,
                  use_native: bool = True) -> List[Dict[str, Any]]:
    """Évalue un lot en parallèle ; résultat dans l'ordre d'entrée.

    Contre-vérification différentielle SYSTÉMATIQUE : chaque chunk natif
    est comparé au Python de référence ; tout écart désactive le binaire
    et recalcule le lot intégralement en Python.
    """
    items = list(items)
    if not items:
        return []
    workers = max(1, min(int(threads or (os.cpu_count() or 1)), 16, len(items)))
    binary = compile_native() if use_native else None
    if binary is not None:
        reqs = [_request(it, arch) for it in items]
        if all(r is not None for r in reqs):
            size = (len(items) + workers - 1) // workers
            chunks = [(k, reqs[k:k + size]) for k in range(0, len(items), size)]

            def run(chunk):
                return chunk[0], _native_batch(binary, chunk[1])

            with ThreadPoolExecutor(max_workers=workers) as pool:
                parsed = list(pool.map(run, chunks))
            refs = None
            healthy = True
            for offset, lines in parsed:
                if lines is None:
                    healthy = False
                    break
                for k, line in enumerate(lines):
                    f = line.split("\t")
                    if len(f) != 13:
                        healthy = False
                        break
                    it = items[offset + k]
                    ref = _analyse(it[0], it[1], it[2], it[3], arch)
                    if not ref["ok"]:
                        if f[1] == "1" or f[2] != ",".join(ref["codes"]):
                            healthy = False
                            break
                        continue
                    try:
                        got = (int(f[3]), int(f[4]), int(f[5]), int(f[6]),
                               int(f[7]), int(f[8]), int(f[9]))
                    except ValueError:
                        healthy = False
                        break
                    want = (ref["cycles"], ref["critical_path"], ref["uops"],
                            ref["ipc_milli"], ref["code_bytes"],
                            ref["energy_pj"], ref["max_regs"])
                    if got != want or f[12] != ref["asm_sha256"]:
                        healthy = False
                        break
                if not healthy:
                    break
            if healthy:
                out = []
                for offset, lines in parsed:
                    for k, line in enumerate(lines):
                        it = items[offset + k]
                        ref = _analyse(it[0], it[1], it[2], it[3], arch)
                        ref["engine"] = "native+python"
                        out.append(ref)
                return out
            disable_native("reference_mismatch")
    with ThreadPoolExecutor(max_workers=workers) as pool:
        return list(pool.map(
            lambda it: _analyse(it[0], it[1], it[2], it[3], arch), items))


def emit_asm(prog, consts, n_inputs, width=64, arch=DEFAULT_ARCH,
             name="aegis_uarch") -> str:
    """Listing d'abaissement natif, prêt à inspecter (voir docstring module)."""
    res = evaluate(prog, consts, n_inputs, width, arch, use_native=False)
    head = [
        "# Aegis-bv Omega — uarch_twin lowering listing",
        "# arch=%s width=%d n_inputs=%d" % (arch, width, n_inputs),
        "# MODELE APPROCHE : ceci n'est PAS une mesure materielle.",
        "# Prologue ABI et piscine de constantes vectorielles resumes.",
    ]
    if not res["ok"]:
        return "\n".join(head + ["# status=UNSUPPORTED codes=" +
                                 ",".join(res["codes"])]) + "\n"
    head += ["# cycles=%d critical_path=%d uops=%d bytes=%d energy_pj=%d"
             % (res["cycles"], res["critical_path"], res["uops"],
                res["code_bytes"], res["energy_pj"]),
             "\t.text", "\t.globl\t%s" % name, "%s:" % name]
    return "\n".join(head + res["asm"].split("\n") + ["\tret"]) + "\n"


def score_candidate(metrics: Dict[str, Any],
                    weights: Optional[Dict[str, float]] = None) -> float:
    """Score composite (plus BAS = meilleur). inf si métriques invalides."""
    if not isinstance(metrics, dict) or not metrics.get("ok"):
        return float("inf")
    w = dict(DEFAULT_WEIGHTS)
    if weights:
        w.update({k: float(v) for k, v in weights.items()})
    return (w["critical_path"] * metrics["critical_path"]
            + w["cycles"] * metrics["cycles"]
            + w["code_bytes"] * metrics["code_bytes"]
            + w["energy_pj"] * metrics["energy_pj"]
            + w["ir_cost"] * metrics.get("ir_cost", 0))


_PARETO_KEYS = ("critical_path", "cycles", "code_bytes", "energy_pj", "ir_cost")


def pareto_front(candidates: Sequence[Dict[str, Any]]) -> List[Dict[str, Any]]:
    """Front de Pareto (non dominés) ; tri déterministe par SHA puis score."""
    ok = [c for c in candidates
          if isinstance(c.get("metrics"), dict) and c["metrics"].get("ok")]
    front = []
    for c in ok:
        v = tuple(c["metrics"][k] for k in _PARETO_KEYS)
        dominated = False
        for o in ok:
            if o is c:
                continue
            u = tuple(o["metrics"][k] for k in _PARETO_KEYS)
            if all(x <= y for x, y in zip(u, v)) and any(x < y for x, y in zip(u, v)):
                dominated = True
                break
        if not dominated:
            front.append(c)
    return sorted(front, key=lambda c: (c["metrics"]["asm_sha256"],
                                        score_candidate(c["metrics"])))


def refine_with_mca(prog, consts, n_inputs, width, arch=DEFAULT_ARCH,
                    cpu=None, timeout=None) -> Dict[str, Any]:
    """Bonus FAIL-SOFT : llvm-mca réel si disponible, sinon rien d'inventé."""
    out = {"available": False, "source": "llvm-mca", "metrics": None,
           "codes": []}
    if shutil.which("llvm-mca") is None:
        out["codes"].append("llvm_mca_missing")
        return out
    try:
        import mca_cost
    except ImportError:
        try:
            from aegis_bv import mca_cost
        except ImportError:
            out["codes"].append("mca_cost_missing")
            return out
    target = cpu or {"x86_64_zen4": "znver4",
                     "x86_64_golden_cove": "sapphirerapids",
                     "arm64_neoverse_v2": "neoverse-v2",
                     "riscv64_u74": "generic-rv64"}.get(arch)
    kw = {"timeout": timeout} if timeout is not None else {}
    try:
        met = mca_cost.mca_metrics(prog, consts, n_inputs, width, target, **kw)
    except Exception:
        met = None
    if met is None:
        out["codes"].append("llvm_mca_inconclusive")
        return out
    out["available"] = True
    out["metrics"] = {"block_rthroughput": met[0], "total_cycles": met[1],
                      "uops": met[2], "cpu": target}
    return out


def self_test() -> Dict[str, Any]:
    """Auto-contrôle différentiel natif/Python (largeurs × architectures)."""
    samples = []
    for w in (8, 16, 32, 64, 128, 256, 512):
        samples.append(([("add", 0, 0, 0, 0)], [0, 1], 1, w))
        samples.append(([("xor", 0, 1, 0, 0), ("and", 2, 0, 0, 0)], [0, 1], 2, w))
    bad, total = [], 0
    for arch in ARCHES:
        rows = evaluate_bulk(samples, arch=arch, threads=2)
        for it, row in zip(samples, rows):
            total += 1
            ref = _analyse(it[0], it[1], it[2], it[3], arch)
            if row["ok"] != ref["ok"] or row.get("asm_sha256") != ref.get("asm_sha256"):
                bad.append((arch, it[3]))
    return {"ok": not bad, "checked": total, "mismatches": bad,
            "native": native_available(), "codes": list(_state["codes"])}