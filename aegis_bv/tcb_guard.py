"""Aegis-bv Omega — Garde de la base de confiance (TCB Guard, module 20/20).

Audit INDÉPENDANT et fail-closed de tout ce qui peut produire un statut de
succès. Ce module ne prouve RIEN : il ne fait que REFUSER. Aucun chemin de
ce fichier ne peut transformer un échec en succès, ni inventer un axiome,
ni fabriquer une preuve.

Quatre responsabilités :
  1. `audit_lean_proof`   — audit d'un artefact `.lean` réellement exécuté :
     hachage SHA-256 du fichier, comparaison au code que le juge prétend
     avoir lancé, stripping des commentaires Lean, refus de `sorry` /
     `sorryAx` / `admit` / `native_decide` / `Mathlib` / `unsafe` / `partial` /
     `opaque` / `@[extern]` / `@[implemented_by]` / `debug.skipKernelTC`,
     exigence d'une tactique admise (`bv_decide` ou `omega`), et parsing
     INDÉPENDANT des rapports `#print axioms` (liste blanche stricte).
  2. `validate_ir`        — intégrité de l'IR SSA 5-tuples `(op,r1,r2,r3,imm)`
     et anti-explosion combinatoire (taille, profondeur SSA, registres,
     largeurs, opcodes, constantes masquées, `imm` borné).
  3. `verify_report` / `verify_audit_chain` — vérification cryptographique des
     rapports et chaînes d'audit produits par `omega_brain.py`.
  4. `attest_tcb`         — empreintes SHA-256 des modules critiques, versions
     des outils de la TCB (lean/rustc/clang/...), et détection de toute
     divergence de la liste blanche d'axiomes avec `lean_judge.py`.

Accélérateurs (jamais des juges) :
  * noyau natif Rust compilé à la volée (SHA-256 + validation + coût +
    profondeur), désactivé définitivement au moindre désaccord avec le
    Python de référence ;
  * multi-cœurs via `concurrent.futures` (agrégation déterministe par SHA) ;
  * registre SQLite en mode WAL (`sqlite3`, stdlib) : un REGISTRE d'audit,
    jamais une autorité — un verdict OK n'est jamais relu depuis la base.

Fail-soft intégral : outil absent, compilateur absent, base corrompue =>
dégradation propre + code de diagnostic, jamais d'exception vers le pipeline
et jamais de statut inventé.

Python stdlib pur (aucun paquet tiers). Commentaires en français ;
identifiants, statuts, codes et clés JSON en anglais.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from typing import Any, Dict, Iterable, List, Optional, Sequence, Tuple

try:  # convention d'import à plat du dépôt, avec repli paquet
    import ir as _ir
    import lean_judge as _lj
except ImportError:  # pragma: no cover - contexte paquet pur
    from aegis_bv import ir as _ir
    from aegis_bv import lean_judge as _lj

__all__ = [
    "ALLOWED_AXIOMS", "PROOF_KINDS", "PROOF_TACTICS", "REQUIRED_LANES",
    "SUCCESS_STATUSES", "GUARD_WIDTHS", "NATIVE_WIDTHS",
    "TcbStore", "attest_tcb", "audit_lean_proof", "canonical_ir",
    "canonical_json", "default_db_path", "default_store", "disable_native",
    "ir_to_text", "native_available", "parse_axiom_reports", "semantic_hash",
    "semantic_hashes_bulk", "sha256_file", "sha256_text", "strip_lean_comments",
    "text_to_ir", "tool_versions", "validate_ir", "verify_audit_chain",
    "verify_report",
]

# ─────────────────────────── Politique (non négociable) ──────────────────────
ALLOWED_AXIOMS = frozenset({
    "propext", "Classical.choice", "Quot.sound",
    "Lean.ofReduceBool", "Lean.trustCompiler",
})
PROOF_KINDS = frozenset({"bv_decide", "toNat_omega"})
PROOF_TACTICS = ("bv_decide", "omega")
REQUIRED_LANES = 176
# Vocabulaire des STATUTS DE RAPPORT (pas des audits) : seul un juge peut
# produire « PROVED ». « OK » est le statut d'un audit local (audit_lean_proof)
# et ne doit JAMAIS être relu comme un succès de preuve (fail-closed).
SUCCESS_STATUSES = frozenset({"PROVED"})
GUARD_SCHEMA_VERSION = 1

GUARD_WIDTHS: Tuple[int, ...] = tuple(_ir.WIDTHS)
NATIVE_WIDTHS: Tuple[int, ...] = (8, 16, 32, 64, 128)

MAX_IR_INSTRUCTIONS = 4096
MAX_IR_CONSTANTS = 1024
MAX_REGISTERS = 8192
MAX_SSA_DEPTH = 1024
MAX_REG_INDEX = 1 << 16
MAX_IMM = 1 << 64
MAX_N_INPUTS = 8
MAX_PROOF_BYTES = 8 << 20
MAX_OUTPUT_BYTES = 8 << 20
MAX_LEDGER_ROWS = 200_000

SHIFTS = tuple(_ir.SHIFTS)
SELECT = _ir.SELECT
EXT_ARITY = dict(_ir.EXT_ARITY)
OPS = frozenset(_ir.OPS)
SIMD_OPS = frozenset(_ir.SIMD_OPS)
OP_COST = dict(_ir.OP_COST)
CONST_SHIFT_OPS = ("vshl32", "vpshufb")

TCB_MODULES = (
    "ir.py", "ops_ext.py", "lean_judge.py", "tcb_guard.py", "pipeline.py",
    "cache.py", "egraph.py", "smt_synth.py", "const_mul.py", "const_div.py",
    "frontend.py", "emitcode.py", "emit_simd.py",
    "engine.rs", "engine_word.rs", "kb_ext.rs",
)
TCB_TOOLS = ("lean", "rustc", "cargo", "clang", "gcc", "llvm-mca",
             "llvm-objdump", "bitwuzla")

_HERE = os.path.dirname(os.path.abspath(__file__))
_BUILD_DIR = os.path.join(_HERE, ".build")
_NATIVE_BIN = os.path.join(_BUILD_DIR, "aegis_tcb_guard")
_NATIVE_SRC = os.path.join(_BUILD_DIR, "tcb_guard_kernel.rs")
_NATIVE_STAMP = os.path.join(_BUILD_DIR, "tcb_guard.stamp")
_NATIVE_FLAGS = ("-C", "opt-level=3", "-C", "panic=abort", "-C", "codegen-units=1")


# ─────────────────────────────── Utilitaires purs ────────────────────────────
def sha256_text(text: str) -> str:
    """SHA-256 hexadécimal d'un texte UTF-8."""
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def canonical_json(obj: Any) -> str:
    """JSON canonique déterministe (compatible `omega_brain.canonical_json`)."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=True, allow_nan=False)


def sha256_file(path: str) -> Tuple[Optional[str], Optional[str]]:
    """Hache un fichier par blocs. Retourne (hash, code_rejet)."""
    try:
        if not os.path.isfile(path):
            return None, "artifact_missing"
        size = os.path.getsize(path)
        if size <= 0:
            return None, "artifact_empty"
        if size > MAX_PROOF_BYTES:
            return None, "artifact_too_large"
        digest = hashlib.sha256()
        with open(path, "rb") as handle:
            while True:
                chunk = handle.read(1 << 16)
                if not chunk:
                    break
                digest.update(chunk)
        return digest.hexdigest(), None
    except OSError:
        return None, "artifact_unreadable"


def _is_int(value: Any) -> bool:
    """Entier strict (les booléens ne sont pas des indices valides)."""
    return isinstance(value, int) and not isinstance(value, bool)


def _reads(inst: Sequence[Any]) -> Tuple[int, ...]:
    """Registres réellement lus — miroir exact de `slicer._operands`."""
    op = inst[0]
    if op in SHIFTS or op in CONST_SHIFT_OPS:
        return (inst[1], inst[2])
    if op == SELECT or EXT_ARITY.get(op) == 3:
        return (inst[1], inst[2], inst[3])
    if EXT_ARITY.get(op) == 1:
        return (inst[1],)
    return (inst[1], inst[2])


def ir_to_text(prog: Sequence[Sequence[Any]]) -> str:
    """Sérialisation lossless des 5-tuples (imm inclus, contrairement à spec IR)."""
    return ";".join(f"{p[0]}:{p[1]},{p[2]},{p[3]},{p[4]}" for p in prog)


def text_to_ir(text: str) -> List[Tuple[str, int, int, int, int]]:
    """Inverse de `ir_to_text`. Lève ValueError sur toute entrée malformée."""
    prog: List[Tuple[str, int, int, int, int]] = []
    for part in text.split(";"):
        part = part.strip()
        if not part:
            continue
        name, _, rest = part.partition(":")
        fields = rest.split(",")
        if len(fields) != 4:
            raise ValueError(f"instruction malformée : {part!r}")
        prog.append((name.strip(), int(fields[0]), int(fields[1]),
                     int(fields[2]), int(fields[3])))
    if not prog:
        raise ValueError("programme vide")
    return prog


def canonical_ir(prog: Sequence[Sequence[Any]], consts: Sequence[int],
                 n_inputs: int, width: int) -> str:
    """Forme canonique versionnée : base des empreintes sémantiques O(1)."""
    mask = (1 << width) - 1
    head = f"tcb1|w={width}|n={n_inputs}|c=" + ",".join(str(int(c) & mask) for c in consts)
    body = ";".join(f"{p[0]}:{p[1]},{p[2]},{p[3]},{p[4]}" for p in prog)
    return head + "|" + body


def semantic_hash(prog: Sequence[Sequence[Any]], consts: Sequence[int],
                  n_inputs: int, width: int) -> str:
    """Empreinte de l'IR canonique (dédup / indexation — jamais une preuve)."""
    return sha256_text(canonical_ir(prog, consts, n_inputs, width))


# ───────────────────────── Validation IR (autorité Python) ───────────────────
def validate_ir(prog: Any, consts: Any, n_inputs: Any, width: Any) -> Dict[str, Any]:
    """Valide l'IR SSA et borne l'espace de recherche. Ne prouve rien.

    Retourne un dict JSON-sérialisable : ok / codes / cost / depth / sha256.
    Tout doute => ok=False (fail-closed). Les codes sont des données machine.
    """
    codes: List[str] = []
    notes: List[str] = []
    out: Dict[str, Any] = {
        "ok": False, "codes": codes, "notes": notes, "width": width,
        "n_inputs": n_inputs, "n_instructions": 0, "n_constants": 0,
        "cost": 0, "depth": 0, "sha256": None, "engine": "python",
    }
    if not _is_int(width) or width not in GUARD_WIDTHS:
        codes.append("width_invalid")
        return out
    if not _is_int(n_inputs) or not 1 <= n_inputs <= MAX_N_INPUTS:
        codes.append("n_inputs_range")
        return out
    if not isinstance(prog, (list, tuple)) or not prog:
        codes.append("prog_empty")
        return out
    if not isinstance(consts, (list, tuple)):
        codes.append("const_type")
        return out
    if len(prog) > MAX_IR_INSTRUCTIONS:
        codes.append("prog_too_large")
        return out
    if len(consts) > MAX_IR_CONSTANTS:
        codes.append("consts_too_large")
    n_base = n_inputs + len(consts)
    if n_base + len(prog) > MAX_REGISTERS:
        codes.append("registers_too_large")
    if codes:
        # Bornes dépassées : refus immédiat, sans allouer ni parcourir le prog
        # (les deux codes sont collectés pour un diagnostic complet).
        return out

    mask = (1 << width) - 1
    for c in consts:
        if not _is_int(c):
            codes.append("const_type")
            return out
        if not 0 <= c <= mask:
            codes.append("const_out_of_mask")
            return out

    out["n_instructions"] = len(prog)
    out["n_constants"] = len(consts)
    depth = [0] * (n_base + len(prog))
    cost = 0
    max_depth = 0
    for i, inst in enumerate(prog):
        if not isinstance(inst, (list, tuple)):
            codes.append("inst_type")
            return out
        if len(inst) != 5:
            codes.append("inst_arity")
            return out
        op = inst[0]
        if not isinstance(op, str) or op not in OPS:
            codes.append("op_unknown")
            return out
        for r in inst[1:4]:
            if not _is_int(r):
                codes.append("reg_type")
                return out
            if r < 0:
                codes.append("reg_negative")
                return out
            if r > MAX_REG_INDEX:
                codes.append("reg_out_of_range")
                return out
        imm = inst[4]
        if not _is_int(imm):
            codes.append("imm_type")
            return out
        if not 0 <= imm < MAX_IMM:
            codes.append("imm_range")
            return out
        if op == "lut3" and imm > 0xFF:
            codes.append("lut3_imm_range")
            return out
        if op in SIMD_OPS and not _ir.simd_width_ok(op, width):
            codes.append("simd_width_invalid")
            return out
        if op == "mulhu" and width > 64:
            notes.append("mulhu_wide_not_emittable")
        limit = n_base + i
        refs = _reads(inst)
        for r in refs:
            if r >= limit:
                codes.append("reg_forward")
                return out
        if op in SHIFTS or op in CONST_SHIFT_OPS:
            if not n_inputs <= inst[2] < n_base:
                codes.append("shift_const_reg")
                return out
        base = 0
        for r in refs:
            if depth[r] > base:
                base = depth[r]
        depth[n_base + i] = base + 1
        if base + 1 > max_depth:
            max_depth = base + 1
        cost += OP_COST.get(op, 1)

    if max_depth > MAX_SSA_DEPTH:
        codes.append("depth_too_large")
        return out
    out["cost"] = cost
    out["depth"] = max_depth
    out["sha256"] = semantic_hash(prog, consts, n_inputs, width)
    out["ok"] = not codes
    return out


# ─────────────────────── Audit des preuves Lean 4 (indépendant) ──────────────
def strip_lean_comments(code: str) -> str:
    """Retire commentaires `--` et `/- ... -/` (imbriqués) et garde les offsets.

    Indispensable : le LEAN_HEADER du dépôt contient littéralement
    « zéro Mathlib, zéro sorry » — un scan naïf rejetterait TOUTES les preuves.
    Les littéraux de chaîne sont préservés.
    """
    out: List[str] = []
    i, n, depth, in_str = 0, len(code), 0, False
    while i < n:
        ch = code[i]
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(code[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if depth > 0:
            if code.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
                continue
            if code.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if code.startswith("--", i):
            j = code.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
            continue
        if code.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_str = True
        out.append(ch)
        i += 1
    return "".join(out)


_FORBIDDEN_SOURCE = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("sorry_axiom", re.compile(r"\bsorryAx\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("axiom_decl", re.compile(r"(?m)^\s*axiom\b")),
    ("mathlib", re.compile(r"\bMathlib\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("partial", re.compile(r"\bpartial\b")),
    ("opaque", re.compile(r"\bopaque\b")),
    ("extern", re.compile(r"@\[\s*extern")),
    ("implemented_by", re.compile(r"@\[\s*implemented_by")),
    ("skip_kernel_tc", re.compile(r"\bdebug\s*\.\s*skipKernelTC\b")),
)
_AXIOM_CMD = re.compile(r"#print\s+axioms\s+([A-Za-z_][\w.']*)")
_REPORT_NONE = re.compile(r"'([^']+)' does not depend on any axioms")
_REPORT_SOME = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", re.S)
_LEAN_ERROR = re.compile(r"(?im)^\s*(?:error|fatal error)\s*:")
_TACTIC_RE = re.compile(r"\b(?:bv_decide|omega)\b")


def parse_axiom_reports(output: str) -> Tuple[Dict[str, List[str]], List[str]]:
    """Parse INDÉPENDANT de `lean_judge._axiom_report` (double implémentation).

    Retourne (name -> axiomes, codes). Un rapport dupliqué est un rejet :
    on ne peut pas savoir lequel porte sur le théorème réellement vérifié.
    """
    codes: List[str] = []
    reports: Dict[str, List[str]] = {}
    seen: Dict[str, int] = {}
    for m in _REPORT_NONE.finditer(output):
        name = m.group(1)
        seen[name] = seen.get(name, 0) + 1
        reports[name] = []
    for m in _REPORT_SOME.finditer(output):
        name = m.group(1)
        seen[name] = seen.get(name, 0) + 1
        reports[name] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for name, count in seen.items():
        if count != 1:
            codes.append("axiom_report_duplicated")
            break
    return reports, codes


def audit_lean_proof(path: Optional[str], output: Optional[str], *,
                     theorem: Optional[str] = None,
                     lean_code: Any = None,
                     expected_sha256: Optional[str] = None,
                     width: Optional[int] = None,
                     store: Optional["TcbStore"] = None) -> Dict[str, Any]:
    """Audite un artefact `.lean` réellement exécuté + la sortie de Lean.

    `lean_code` : code (str) ou liste de codes acceptables — l'artefact sur
    disque doit être octet pour octet l'un d'eux (détecte toute modification
    postérieure à l'exécution, ou un artefact substitué).

    Statuts rendus : "OK" / "REJECTED" / "MISSING". Jamais "PROVED" : ce
    module n'est pas un juge, il ne fait que refuser.
    """
    codes: List[str] = []
    verdict: Dict[str, Any] = {
        "ok": False, "status": "MISSING", "codes": codes, "axioms": [],
        "theorems": [], "sha256": None, "bytes": 0, "width": width,
        "tactics": [], "path": path, "expected_sha256": None,
    }
    if not isinstance(path, str) or not path:
        codes.append("artifact_path_missing")
        return verdict
    digest, reason = sha256_file(path)
    if reason is not None:
        codes.append(reason)
        return verdict
    verdict["sha256"] = digest
    verdict["bytes"] = os.path.getsize(path)
    verdict["status"] = "REJECTED"

    if expected_sha256 is not None:
        if not isinstance(expected_sha256, str) or expected_sha256.lower() != digest:
            codes.append("expected_hash_mismatch")

    try:
        with open(path, "r", encoding="utf-8", errors="replace") as handle:
            source = handle.read(MAX_PROOF_BYTES + 1)
    except OSError:
        codes.append("artifact_unreadable")
        return verdict

    if lean_code is not None:
        accepted = [lean_code] if isinstance(lean_code, str) else list(lean_code)
        hashes = {sha256_text(c) for c in accepted if isinstance(c, str)}
        if not hashes or digest not in hashes:
            codes.append("artifact_content_mismatch")
        # Liaison du registre : l'audit est historisé sous l'empreinte de la
        # preuve ATTENDUE (pas seulement de l'artefact) — un artefact substitué
        # reste rattaché à la preuve qu'il prétend être (piste d'audit complète).
        if len(hashes) == 1:
            verdict["expected_sha256"] = next(iter(hashes))
        elif digest in hashes:
            verdict["expected_sha256"] = digest

    stripped = strip_lean_comments(source)
    for name, pattern in _FORBIDDEN_SOURCE:
        if pattern.search(stripped):
            codes.append("forbidden_source:" + name)
    tactics = sorted({m.group(0) for m in _TACTIC_RE.finditer(stripped)})
    verdict["tactics"] = tactics
    if not any(t in PROOF_TACTICS for t in tactics):
        codes.append("proof_tactic_missing")

    commands = _AXIOM_CMD.findall(stripped)
    if not commands:
        codes.append("axiom_command_missing")
    if theorem is not None:
        if theorem not in commands:
            codes.append("axiom_command_missing")

    if not isinstance(output, str) or not output:
        codes.append("lean_output_missing")
        output = ""
    if len(output) > MAX_OUTPUT_BYTES:
        codes.append("lean_output_too_large")
        output = output[:MAX_OUTPUT_BYTES]
    if "sorryAx" in output:
        codes.append("forbidden_output:sorry_axiom")
    if "declaration uses 'sorry'" in output or re.search(r"\bsorry\b", output):
        codes.append("forbidden_output:sorry")
    if _LEAN_ERROR.search(output):
        codes.append("lean_error_in_output")

    reports, report_codes = parse_axiom_reports(output)
    codes.extend(report_codes)
    verdict["theorems"] = sorted(reports)
    wanted = [theorem] if theorem is not None else sorted(set(commands))
    all_axioms: List[str] = []
    for name in wanted:
        if name not in reports:
            codes.append("axiom_report_missing")
            continue
        axioms = reports[name]
        all_axioms.extend(axioms)
        forbidden = [a for a in axioms if a not in ALLOWED_AXIOMS]
        if forbidden:
            codes.append("axioms_forbidden")
    verdict["axioms"] = sorted(set(all_axioms))

    # Double implémentation : désaccord avec le juge => rejet (défense en
    # profondeur ; le juge reste seul à produire un statut de preuve).
    if theorem is not None and not codes:
        try:
            judge_ok, _detail = _lj._axiom_report(output, theorem)
        except Exception:
            judge_ok = False
        if not judge_ok:
            codes.append("judge_audit_disagreement")

    verdict["ok"] = not codes
    verdict["status"] = "OK" if verdict["ok"] else "REJECTED"
    if store is not None:
        store.record_proof(verdict)
    return verdict


# ─────────────────── Vérification des rapports / chaînes d'audit ─────────────
def verify_audit_chain(report: Any) -> Tuple[bool, List[str]]:
    """Recalcule la chaîne SHA-256 de `omega_brain` (pur, sans E/S)."""
    codes: List[str] = []
    if not isinstance(report, dict):
        return False, ["report_type"]
    trials = report.get("trials", [])
    if not isinstance(trials, list):
        return False, ["audit_trials_type"]
    head = "0" * 64
    for trial in trials:
        if not isinstance(trial, dict):
            return False, ["audit_trial_type"]
        entry = {k: v for k, v in trial.items() if k != "entry_hash"}
        try:
            payload = head + canonical_json(entry)
        except (TypeError, ValueError):
            return False, ["audit_entry_not_serializable"]
        expected = hashlib.sha256(payload.encode("utf-8")).hexdigest()
        if trial.get("entry_hash") != expected:
            codes.append("audit_chain_broken")
            break
        head = expected
    if not codes and report.get("audit_head") != head:
        codes.append("audit_head_mismatch")
    return (not codes), codes


def verify_report(report: Any, *, source: Optional[str] = None,
                  candidate: Optional[str] = None,
                  check_artifact: bool = True) -> Dict[str, Any]:
    """Vérifie un rapport Omega : chaîne + évidence + liaison cryptographique."""
    ok_chain, codes = verify_audit_chain(report)
    codes = list(codes)
    status = report.get("status") if isinstance(report, dict) else None
    trials = report.get("trials", []) if isinstance(report, dict) else []
    if isinstance(status, str) and status in SUCCESS_STATUSES:
        evidence = report.get("evidence")
        if not isinstance(evidence, dict):
            codes.append("evidence_missing")
        else:
            if evidence.get("lanes") != REQUIRED_LANES:
                codes.append("lanes_mismatch")
            diff = evidence.get("diff_check")
            if not isinstance(diff, dict) or diff.get("passed") is not True \
                    or diff.get("lanes") != REQUIRED_LANES:
                codes.append("diff_check_unverified")
            bw = evidence.get("bitwuzla")
            if not isinstance(bw, dict) or bw.get("passed") is not True:
                codes.append("bitwuzla_unverified")
            lean = evidence.get("lean")
            if not isinstance(lean, dict) or lean.get("passed") is not True:
                codes.append("lean_unverified")
            else:
                if lean.get("kind") not in PROOF_KINDS:
                    codes.append("proof_kind_invalid")
                if lean.get("sorry_free") is not True:
                    codes.append("sorry_present")
                axioms = lean.get("axioms")
                if not isinstance(axioms, list) or not all(isinstance(a, str) for a in axioms) \
                        or not frozenset(axioms).issubset(ALLOWED_AXIOMS):
                    codes.append("axioms_forbidden")
                digest = lean.get("proof_sha256")
                if not isinstance(digest, str) or len(digest) != 64:
                    codes.append("proof_hash_missing")
                elif check_artifact and isinstance(lean.get("proof_path"), str):
                    actual, reason = sha256_file(lean["proof_path"])
                    if reason is not None:
                        codes.append(reason)
                    elif actual != digest.lower():
                        codes.append("artifact_hash_mismatch")
            best = report.get("best_candidate")
            if not isinstance(best, str) or not best:
                codes.append("best_candidate_missing")
            elif evidence.get("candidate_sha256") != sha256_text(best):
                codes.append("binding_candidate")
            if source is not None and evidence.get("source_sha256") != sha256_text(source):
                codes.append("binding_source")
            if candidate is not None and evidence.get("candidate_sha256") != sha256_text(candidate):
                codes.append("binding_candidate")
        if not any(isinstance(t, dict) and t.get("evidence_valid") is True for t in trials):
            codes.append("trial_evidence_missing")
    return {
        "ok": not codes, "codes": codes, "chain_ok": ok_chain,
        "audit_head": report.get("audit_head") if isinstance(report, dict) else None,
        "trials": len(trials) if isinstance(trials, list) else 0,
        "verified": isinstance(status, str) and status in SUCCESS_STATUSES and not codes,
    }


# ──────────────────────────── Noyau natif (Rust) ─────────────────────────────
_RUST_SRC = r'''// Aegis-bv Omega — noyau TCB (SHA-256 + validation IR + coût + profondeur).
// Compilé à la volée par tcb_guard.py. JAMAIS une autorité : le Python de
// référence re-valide et désactive ce noyau au moindre désaccord.
// Protocole ligne : "V\t<w>\t<n>\t<consts|->\t<spec|->"  -> "R\tok\tcodes\tcost\tdepth\tsha"
//                 "B\t<count>" + count lignes V         -> count lignes R (ordre préservé)
//                 "P" -> "PONG" ; "Q" -> sortie.
use std::io::{self, BufRead, Write};

const K: [u32; 64] = [
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];

fn sha256(msg: &[u8]) -> String {
    let mut h: [u32; 8] = [0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
                           0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
    let mut data = msg.to_vec();
    let bits = (msg.len() as u64).wrapping_mul(8);
    data.push(0x80);
    while data.len() % 64 != 56 { data.push(0); }
    data.extend_from_slice(&bits.to_be_bytes());
    for chunk in data.chunks(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([chunk[4*i],chunk[4*i+1],chunk[4*i+2],chunk[4*i+3]]);
        }
        for i in 16..64 {
            let a = w[i-15]; let b = w[i-2];
            let s0 = a.rotate_right(7) ^ a.rotate_right(18) ^ (a >> 3);
            let s1 = b.rotate_right(17) ^ b.rotate_right(19) ^ (b >> 10);
            w[i] = w[i-16].wrapping_add(s0).wrapping_add(w[i-7]).wrapping_add(s1);
        }
        let (mut a,mut b,mut c,mut d,mut e,mut f,mut g,mut hh) =
            (h[0],h[1],h[2],h[3],h[4],h[5],h[6],h[7]);
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g; g = f; f = e; e = d.wrapping_add(t1);
            d = c; c = b; b = a; a = t1.wrapping_add(t2);
        }
        h[0]=h[0].wrapping_add(a); h[1]=h[1].wrapping_add(b);
        h[2]=h[2].wrapping_add(c); h[3]=h[3].wrapping_add(d);
        h[4]=h[4].wrapping_add(e); h[5]=h[5].wrapping_add(f);
        h[6]=h[6].wrapping_add(g); h[7]=h[7].wrapping_add(hh);
    }
    let mut s = String::with_capacity(64);
    for v in h.iter() { s.push_str(&format!("{:08x}", v)); }
    s
}

// kind: 0=binaire, 1=shift-const, 2=3 opérandes, 3=unaire
fn op_info(n: &str) -> Option<(u8, u32)> {
    Some(match n {
        "add"|"sub"|"xor"|"and"|"or" => (0,1),
        "mul" => (0,5), "mulhu" => (0,5),
        "udiv"|"urem" => (0,20),
        "shl"|"ashr"|"lshr"|"rotl"|"rotr" => (1,1),
        "icmpeq"|"icmpult"|"icmpslt" => (0,1),
        "select" => (2,1),
        "vadd32"|"vsub32"|"vxor128"|"vxor256"|"vxor512" => (0,1),
        "vshl32"|"vpshufb" => (1,1),
        "lut3" => (2,1), "pmaddwd" => (0,1), "vpmovmskb" => (3,1),
        _ => return None,
    })
}
fn is_simd(n: &str) -> bool {
    matches!(n, "vadd32"|"vsub32"|"vxor128"|"vshl32"|"vpshufb"|"vxor256"|"vxor512"
              |"lut3"|"pmaddwd"|"vpmovmskb")
}
fn simd_ok(n: &str, w: u32) -> bool {
    match n {
        "vadd32"|"vsub32"|"vshl32"|"lut3" => w==128||w==256||w==512,
        "vxor128" => w==128, "vxor256" => w==256, "vxor512" => w==512,
        "vpshufb"|"pmaddwd"|"vpmovmskb" => w==128,
        _ => false,
    }
}

struct Out { ok: bool, codes: Vec<&'static str>, cost: u64, depth: u64, sha: String }

fn process(width_s: &str, n_s: &str, consts_s: &str, spec_s: &str) -> Out {
    let mut o = Out { ok:false, codes:Vec::new(), cost:0, depth:0, sha:String::new() };
    let width: u32 = match width_s.parse() { Ok(v)=>v, Err(_)=>{ o.codes.push("width_invalid"); return o; } };
    if !matches!(width, 8|16|32|64|128|256|512) { o.codes.push("width_invalid"); return o; }
    let n: usize = match n_s.parse() { Ok(v)=>v, Err(_)=>{ o.codes.push("n_inputs_range"); return o; } };
    if n < 1 || n > 8 { o.codes.push("n_inputs_range"); return o; }
    let mask: u128 = if width >= 128 { u128::MAX } else { (1u128 << width) - 1 };
    let mut consts: Vec<u128> = Vec::new();
    if consts_s != "-" && !consts_s.is_empty() {
        for tok in consts_s.split(',') {
            let v: u128 = match tok.parse::<u128>() {
                Ok(v) => v,
                Err(_) => match tok.parse::<i128>() {
                    Ok(v) if v < 0 => { o.codes.push("const_out_of_mask"); return o; }
                    _ => { o.codes.push("const_type"); return o; }
                }
            };
            if v > mask { o.codes.push("const_out_of_mask"); return o; }
            consts.push(v & mask);
        }
    }
    let consts_too_many = consts.len() > 1024;
    let mut prog: Vec<(String,[i64;3],u64,u8,u32)> = Vec::new();
    if spec_s == "-" || spec_s.is_empty() { o.codes.push("prog_empty"); return o; }
    for part in spec_s.split(';') {
        if part.is_empty() { continue; }
        let (name, rest) = match part.split_once(':') { Some(x)=>x, None=>{ o.codes.push("inst_arity"); return o; } };
        let f: Vec<&str> = rest.split(',').collect();
        if f.len() != 4 { o.codes.push("inst_arity"); return o; }
        let info = match op_info(name) { Some(i)=>i, None=>{ o.codes.push("op_unknown"); return o; } };
        let mut regs = [0i64;3];
        for k in 0..3 {
            regs[k] = match f[k].parse::<i64>() { Ok(v)=>v, Err(_)=>{ o.codes.push("reg_type"); return o; } };
            if regs[k] < 0 { o.codes.push("reg_negative"); return o; }
            if regs[k] > 65536 { o.codes.push("reg_out_of_range"); return o; }
        }
        let imm: u64 = match f[3].parse::<u64>() { Ok(v)=>v, Err(_)=>{ o.codes.push("imm_type"); return o; } };
        if name == "lut3" && imm > 255 { o.codes.push("lut3_imm_range"); return o; }
        if is_simd(name) && !simd_ok(name, width) { o.codes.push("simd_width_invalid"); return o; }
        prog.push((name.to_string(), regs, imm, info.0, info.1));
    }
    if prog.is_empty() { o.codes.push("prog_empty"); return o; }
    if prog.len() > 4096 { o.codes.push("prog_too_large"); return o; }
    if consts_too_many { o.codes.push("consts_too_large"); }
    let n_base = n + consts.len();
    if n_base + prog.len() > 8192 { o.codes.push("registers_too_large"); }
    if !o.codes.is_empty() { return o; }
    let mut depth = vec![0u64; n_base + prog.len()];
    let mut max_depth = 0u64;
    for (i, inst) in prog.iter().enumerate() {
        let (_name, regs, _imm, kind, cost) = inst;
        let refs: Vec<usize> = match kind {
            1 => vec![regs[0] as usize, regs[1] as usize],
            2 => vec![regs[0] as usize, regs[1] as usize, regs[2] as usize],
            3 => vec![regs[0] as usize],
            _ => vec![regs[0] as usize, regs[1] as usize],
        };
        let limit = n_base + i;
        for r in refs.iter() { if *r >= limit { o.codes.push("reg_forward"); return o; } }
        if *kind == 1 && !(regs[1] as usize >= n && (regs[1] as usize) < n_base) {
            o.codes.push("shift_const_reg"); return o;
        }
        let mut base = 0u64;
        for r in refs.iter() { if depth[*r] > base { base = depth[*r]; } }
        depth[n_base + i] = base + 1;
        if base + 1 > max_depth { max_depth = base + 1; }
        o.cost += *cost as u64;
    }
    if max_depth > 1024 { o.codes.push("depth_too_large"); return o; }
    let mut canon = format!("tcb1|w={}|n={}|c=", width, n);
    for (k, c) in consts.iter().enumerate() {
        if k > 0 { canon.push(','); }
        canon.push_str(&c.to_string());
    }
    canon.push('|');
    for (i, inst) in prog.iter().enumerate() {
        if i > 0 { canon.push(';'); }
        canon.push_str(&format!("{}:{},{},{},{}", inst.0, inst.1[0], inst.1[1], inst.1[2], inst.2));
    }
    o.sha = sha256(canon.as_bytes());
    o.depth = max_depth;
    o.ok = o.codes.is_empty();
    o
}

fn line_out(o: &Out) -> String {
    let codes = if o.codes.is_empty() { "-".to_string() } else { o.codes.join(",") };
    format!("R\t{}\t{}\t{}\t{}\t{}", if o.ok {1} else {0}, codes, o.cost, o.depth,
            if o.sha.is_empty() { "-" } else { &o.sha })
}

fn handle(line: &str) -> Option<String> {
    let f: Vec<&str> = line.split('\t').collect();
    if f.is_empty() { return None; }
    if f[0] == "P" { return Some("PONG".to_string()); }
    if f[0] == "Q" { return None; }
    if f[0] == "V" && f.len() == 5 {
        return Some(line_out(&process(f[1], f[2], f[3], f[4])));
    }
    Some("R\t0\trequest_invalid\t0\t0\t-".to_string())
}

fn main() {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = stdout.lock();
    let mut lines = stdin.lock().lines();
    while let Some(Ok(line)) = lines.next() {
        let line = line.trim_end_matches('\r').to_string();
        if line.is_empty() { continue; }
        if line == "Q" { break; }
        let head: Vec<&str> = line.split('\t').collect();
        if head[0] == "B" && head.len() == 2 {
            let count: usize = head[1].parse().unwrap_or(0);
            let mut jobs: Vec<String> = Vec::with_capacity(count);
            for _ in 0..count {
                match lines.next() { Some(Ok(l)) => jobs.push(l), _ => break }
            }
            let results: Vec<String> = if jobs.len() > 1 {
                let nthreads = std::thread::available_parallelism()
                    .map(|v| v.get()).unwrap_or(1).min(jobs.len()).min(16);
                let chunk = (jobs.len() + nthreads - 1) / nthreads;
                let mut acc: Vec<Vec<String>> = Vec::new();
                std::thread::scope(|scope| {
                    let mut handles = Vec::new();
                    for part in jobs.chunks(chunk.max(1)) {
                        handles.push(scope.spawn(move || {
                            part.iter().map(|j| handle(j).unwrap_or_else(
                                || "R\t0\trequest_invalid\t0\t0\t-".to_string())).collect::<Vec<String>>()
                        }));
                    }
                    for h in handles { acc.push(h.join().unwrap_or_default()); }
                });
                acc.into_iter().flatten().collect()
            } else {
                jobs.iter().map(|j| handle(j).unwrap_or_else(
                    || "R\t0\trequest_invalid\t0\t0\t-".to_string())).collect()
            };
            for r in results { let _ = writeln!(out, "{}", r); }
            let _ = out.flush();
            continue;
        }
        if let Some(r) = handle(&line) { let _ = writeln!(out, "{}", r); }
        let _ = out.flush();
    }
}
'''

_native_lock = threading.RLock()
_native_state: Dict[str, Any] = {"bin": None, "disabled": False, "checked": False,
                                 "codes": []}


def disable_native(reason: str = "manual") -> None:
    """Désactive définitivement le noyau natif (fail-soft, jamais bloquant)."""
    with _native_lock:
        _native_state["disabled"] = True
        _native_state["bin"] = None
        code = "native_disabled:" + reason
        if code not in _native_state["codes"]:
            _native_state["codes"].append(code)


def _compile_native() -> Optional[str]:
    """Compile le noyau à la volée (comme engine.rs). None si indisponible."""
    with _native_lock:
        if _native_state["disabled"]:
            return None
        if _native_state["bin"]:
            return _native_state["bin"]
        if shutil.which("rustc") is None:
            disable_native("rustc_missing")
            return None
        stamp_value = sha256_text(_RUST_SRC + "\x00" + "\x00".join(_NATIVE_FLAGS))[:16]
        try:
            os.makedirs(_BUILD_DIR, exist_ok=True)
            binary = _NATIVE_BIN + (".exe" if os.name == "nt" else "")
            if os.path.exists(binary) and os.path.exists(_NATIVE_STAMP):
                with open(_NATIVE_STAMP, "r", encoding="utf-8") as handle:
                    if handle.read().strip() == stamp_value:
                        _native_state["bin"] = binary
                        return binary
            with open(_NATIVE_SRC, "w", encoding="utf-8") as handle:
                handle.write(_RUST_SRC)
            fd, tmp_bin = tempfile.mkstemp(prefix="tcb_kernel_", dir=_BUILD_DIR)
            os.close(fd)
            os.unlink(tmp_bin)
            proc = subprocess.run(
                ["rustc", *_NATIVE_FLAGS, "-o", tmp_bin, _NATIVE_SRC],
                capture_output=True, text=True, timeout=600)
            if proc.returncode != 0:
                if os.path.exists(tmp_bin):
                    os.unlink(tmp_bin)
                disable_native("compile_failed")
                return None
            os.replace(tmp_bin, binary)
            with open(_NATIVE_STAMP, "w", encoding="utf-8") as handle:
                handle.write(stamp_value)
            _native_state["bin"] = binary
            return binary
        except (OSError, subprocess.SubprocessError):
            disable_native("compile_error")
            return None


def native_available() -> bool:
    """Vrai si le noyau natif est compilé et non désactivé."""
    return _compile_native() is not None


def _native_batch(binary: str, requests: Sequence[str],
                  timeout: float = 120.0) -> Optional[List[str]]:
    """Exécute un lot en mode B (threads natifs). None sur tout incident."""
    payload = f"B\t{len(requests)}\n" + "\n".join(requests) + "\nQ\n"
    try:
        proc = subprocess.run([binary], input=payload, capture_output=True,
                              text=True, timeout=timeout)
    except (OSError, subprocess.SubprocessError):
        return None
    if proc.returncode != 0:
        return None
    lines = [ln for ln in (proc.stdout or "").splitlines() if ln.startswith("R\t")]
    if len(lines) != len(requests):
        return None
    return lines


def _encode_request(prog: Any, consts: Any, n_inputs: Any, width: Any) -> Optional[str]:
    """Sérialise une requête V ; None si l'entrée n'est pas transmissible."""
    if not _is_int(width) or not _is_int(n_inputs):
        return None
    if not isinstance(prog, (list, tuple)) or not isinstance(consts, (list, tuple)):
        return None
    parts = []
    for inst in prog:
        if not isinstance(inst, (list, tuple)) or len(inst) != 5:
            return None
        if not isinstance(inst[0], str) or any(not _is_int(v) for v in inst[1:]):
            return None
        parts.append(f"{inst[0]}:{inst[1]},{inst[2]},{inst[3]},{inst[4]}")
    if any(not _is_int(c) for c in consts):
        return None
    cstr = ",".join(str(c) for c in consts) if consts else "-"
    sstr = ";".join(parts) if parts else "-"
    return f"V\t{width}\t{n_inputs}\t{cstr}\t{sstr}"


def _python_item(item: Tuple[Any, Any, Any, Any]) -> Dict[str, Any]:
    prog, consts, n_inputs, width = item
    verdict = validate_ir(prog, consts, n_inputs, width)
    return {"sha256": verdict["sha256"], "ok": verdict["ok"],
            "codes": list(verdict["codes"]), "cost": verdict["cost"],
            "depth": verdict["depth"], "engine": "python"}


def semantic_hashes_bulk(items: Sequence[Tuple[Any, Any, Any, Any]], *,
                         threads: Optional[int] = None,
                         use_native: bool = True) -> List[Dict[str, Any]]:
    """Hache/valide un lot en parallèle. Résultat dans l'ordre d'entrée.

    Le natif n'est qu'un accélérateur : chaque chunk est contre-vérifié sur
    son premier élément contre le Python de référence ; tout désaccord
    désactive le natif et recalcule TOUT en Python (fail-closed).
    """
    items = list(items)
    if not items:
        return []
    workers = max(1, min(int(threads or (os.cpu_count() or 1)), 16, len(items)))
    binary = _compile_native() if use_native else None
    eligible = binary is not None and all(
        _is_int(it[3]) and it[3] in NATIVE_WIDTHS for it in items)
    if eligible:
        requests = [_encode_request(*it) for it in items]
        if all(r is not None for r in requests):
            size = (len(items) + workers - 1) // workers
            chunks = [(k, requests[k:k + size]) for k in range(0, len(items), size)]

            def run(chunk: Tuple[int, List[str]]) -> Tuple[int, Optional[List[str]]]:
                return chunk[0], _native_batch(binary, chunk[1])

            with ThreadPoolExecutor(max_workers=workers) as pool:
                parsed = list(pool.map(run, chunks))
            results: List[Optional[Dict[str, Any]]] = [None] * len(items)
            healthy = True
            for offset, lines in parsed:
                if lines is None:
                    healthy = False
                    break
                for k, line in enumerate(lines):
                    fields = line.split("\t")
                    if len(fields) != 6:
                        healthy = False
                        break
                    idx = offset + k
                    if idx >= len(results):
                        # Sortie native hors bornes (trop de lignes) : noyau
                        # non conforme -> désactivé, recalcul Python intégral.
                        disable_native("native_output_malformed")
                        healthy = False
                        break
                    results[idx] = {
                        "sha256": None if fields[5] == "-" else fields[5],
                        "ok": fields[1] == "1",
                        "codes": [] if fields[2] == "-" else fields[2].split(","),
                        "cost": int(fields[3]), "depth": int(fields[4]),
                        "engine": "native",
                    }
                if not healthy:
                    break
            if healthy and all(r is not None for r in results):
                for offset, _lines in parsed:
                    reference = _python_item(items[offset])
                    got = results[offset]
                    if (got["sha256"] != reference["sha256"]
                            or got["ok"] != reference["ok"]
                            or got["codes"] != reference["codes"]
                            or got["cost"] != reference["cost"]
                            or got["depth"] != reference["depth"]):
                        disable_native("reference_mismatch")
                        healthy = False
                        break
            if healthy and all(r is not None for r in results):
                return [r for r in results if r is not None]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        return list(pool.map(_python_item, items))


def aggregate_by_sha(rows: Sequence[Dict[str, Any]]) -> List[Dict[str, Any]]:
    """Agrégation déterministe (tri par empreinte puis coût)."""
    return sorted(rows, key=lambda r: (r.get("sha256") or "", r.get("cost", 0)))


# ─────────────────────────── Registre SQLite (WAL) ───────────────────────────
def default_db_path() -> str:
    """Chemin du registre — respecte AEGIS_CACHE / V13_CACHE comme le dépôt."""
    base = os.environ.get("AEGIS_CACHE") or os.environ.get("V13_CACHE")
    directory = os.path.dirname(os.path.abspath(base)) if base else os.path.join(_HERE, ".cache")
    return os.path.join(directory, "tcb_guard.sqlite3")


class TcbStore:
    """Registre d'audit SQLite en mode WAL. JAMAIS une autorité de verdict.

    Un `ok=True` n'est jamais relu depuis la base pour décider quoi que ce
    soit : les verdicts sont toujours recalculés. La base ne sert qu'à
    l'historique, la corrélation et le diagnostic.
    """

    def __init__(self, path: Optional[str] = None) -> None:
        self.path = path or default_db_path()
        self.codes: List[str] = []
        self._lock = threading.RLock()
        self._conn: Optional[sqlite3.Connection] = None
        self._open()

    def _open(self) -> None:
        try:
            directory = os.path.dirname(os.path.abspath(self.path))
            os.makedirs(directory, exist_ok=True)
            conn = sqlite3.connect(self.path, timeout=30.0, isolation_level=None,
                                   check_same_thread=False)
            conn.execute("PRAGMA journal_mode=WAL")
            conn.execute("PRAGMA synchronous=FULL")
            conn.execute("""CREATE TABLE IF NOT EXISTS proof_audit(
                id INTEGER PRIMARY KEY, created REAL NOT NULL, theorem TEXT,
                proof_sha TEXT, status TEXT NOT NULL, ok INTEGER NOT NULL,
                codes TEXT NOT NULL, axioms TEXT NOT NULL, bytes INTEGER,
                path TEXT, payload TEXT NOT NULL)""")
            conn.execute("""CREATE TABLE IF NOT EXISTS ir_audit(
                id INTEGER PRIMARY KEY, created REAL NOT NULL, ir_sha TEXT,
                width INTEGER, ok INTEGER NOT NULL, codes TEXT NOT NULL,
                payload TEXT NOT NULL)""")
            conn.execute("""CREATE TABLE IF NOT EXISTS report_audit(
                id INTEGER PRIMARY KEY, created REAL NOT NULL, audit_head TEXT,
                ok INTEGER NOT NULL, codes TEXT NOT NULL, payload TEXT NOT NULL)""")
            conn.execute("""CREATE TABLE IF NOT EXISTS tcb_manifest(
                id INTEGER PRIMARY KEY, created REAL NOT NULL,
                manifest_sha TEXT NOT NULL UNIQUE, ok INTEGER NOT NULL,
                codes TEXT NOT NULL, payload TEXT NOT NULL)""")
            conn.execute("CREATE INDEX IF NOT EXISTS ix_proof_sha ON proof_audit(proof_sha)")
            conn.execute("CREATE INDEX IF NOT EXISTS ix_ir_sha ON ir_audit(ir_sha)")
            conn.execute("CREATE INDEX IF NOT EXISTS ix_head ON report_audit(audit_head)")
            self._conn = conn
        except (sqlite3.Error, OSError):
            self._conn = None
            self.codes.append("store_open_failed")

    @property
    def available(self) -> bool:
        return self._conn is not None

    def journal_mode(self) -> Optional[str]:
        with self._lock:
            if self._conn is None:
                return None
            try:
                return str(self._conn.execute("PRAGMA journal_mode").fetchone()[0])
            except sqlite3.Error:
                return None

    def _insert(self, sql: str, args: Sequence[Any]) -> bool:
        with self._lock:
            if self._conn is None:
                return False
            try:
                self._conn.execute(sql, args)
                return True
            except sqlite3.Error:
                if "store_write_failed" not in self.codes:
                    self.codes.append("store_write_failed")
                return False

    def record_proof(self, verdict: Dict[str, Any]) -> bool:
        return self._insert(
            "INSERT INTO proof_audit(created,theorem,proof_sha,status,ok,codes,axioms,bytes,path,payload)"
            " VALUES(?,?,?,?,?,?,?,?,?,?)",
            (time.time(), (verdict.get("theorems") or [None])[0],
             verdict.get("expected_sha256") or verdict.get("sha256"),
             verdict.get("status"),
             1 if verdict.get("ok") else 0, ",".join(verdict.get("codes") or []),
             ",".join(verdict.get("axioms") or []), verdict.get("bytes"),
             verdict.get("path"), canonical_json(verdict)))

    def record_ir(self, verdict: Dict[str, Any]) -> bool:
        return self._insert(
            "INSERT INTO ir_audit(created,ir_sha,width,ok,codes,payload) VALUES(?,?,?,?,?,?)",
            (time.time(), verdict.get("sha256"), verdict.get("width"),
             1 if verdict.get("ok") else 0, ",".join(verdict.get("codes") or []),
             canonical_json(verdict)))

    def record_report(self, verdict: Dict[str, Any]) -> bool:
        return self._insert(
            "INSERT INTO report_audit(created,audit_head,ok,codes,payload) VALUES(?,?,?,?,?)",
            (time.time(), verdict.get("audit_head"), 1 if verdict.get("ok") else 0,
             ",".join(verdict.get("codes") or []), canonical_json(verdict)))

    def record_manifest(self, manifest: Dict[str, Any]) -> bool:
        return self._insert(
            "INSERT OR IGNORE INTO tcb_manifest(created,manifest_sha,ok,codes,payload)"
            " VALUES(?,?,?,?,?)",
            (time.time(), manifest.get("manifest_sha256"),
             1 if manifest.get("ok") else 0, ",".join(manifest.get("codes") or []),
             canonical_json(manifest)))

    def history_proof(self, proof_sha: str, limit: int = 32) -> List[Dict[str, Any]]:
        with self._lock:
            if self._conn is None:
                return []
            try:
                rows = self._conn.execute(
                    "SELECT status,ok,codes,created FROM proof_audit WHERE proof_sha=?"
                    " ORDER BY id DESC LIMIT ?", (proof_sha, int(limit))).fetchall()
            except sqlite3.Error:
                return []
        return [{"status": r[0], "ok": bool(r[1]),
                 "codes": r[2].split(",") if r[2] else [], "created": r[3]} for r in rows]

    def counts(self) -> Dict[str, int]:
        with self._lock:
            if self._conn is None:
                return {}
            out: Dict[str, int] = {}
            for table in ("proof_audit", "ir_audit", "report_audit", "tcb_manifest"):
                try:
                    out[table] = int(self._conn.execute(f"SELECT COUNT(*) FROM {table}").fetchone()[0])
                except sqlite3.Error:
                    out[table] = -1
            return out

    def prune(self, max_rows: int = MAX_LEDGER_ROWS) -> bool:
        with self._lock:
            if self._conn is None:
                return False
            try:
                for table in ("proof_audit", "ir_audit", "report_audit"):
                    self._conn.execute(
                        f"DELETE FROM {table} WHERE id NOT IN"
                        f" (SELECT id FROM {table} ORDER BY id DESC LIMIT ?)",
                        (int(max_rows),))
                return True
            except sqlite3.Error:
                return False

    def close(self) -> None:
        with self._lock:
            if self._conn is not None:
                try:
                    self._conn.close()
                except sqlite3.Error:
                    self.codes.append("store_close_failed")
                self._conn = None


_stores: Dict[str, TcbStore] = {}
_stores_lock = threading.RLock()


def default_store() -> TcbStore:
    """Registre partagé par chemin (créé paresseusement, fail-soft)."""
    path = default_db_path()
    with _stores_lock:
        store = _stores.get(path)
        if store is None:
            store = TcbStore(path)
            _stores[path] = store
        return store


# ─────────────────────────── Attestation de la TCB ───────────────────────────
_tool_cache: Dict[str, Optional[str]] = {}
_tool_lock = threading.RLock()


def tool_versions(tools: Sequence[str] = TCB_TOOLS) -> Dict[str, Optional[str]]:
    """Versions des outils de la TCB (fail-soft, mémoïsé, jamais bloquant)."""
    out: Dict[str, Optional[str]] = {}
    for name in tools:
        with _tool_lock:
            if name in _tool_cache:
                out[name] = _tool_cache[name]
                continue
        version: Optional[str] = None
        if shutil.which(name) is not None:
            try:
                proc = subprocess.run([name, "--version"], capture_output=True,
                                      text=True, timeout=20)
                text = (proc.stdout or proc.stderr or "").strip()
                if proc.returncode == 0 and text:
                    version = text.splitlines()[0][:200]
            except (OSError, subprocess.SubprocessError):
                version = None
        with _tool_lock:
            _tool_cache[name] = version
        out[name] = version
    return out


def attest_tcb(*, modules: Sequence[str] = TCB_MODULES,
               store: Optional[TcbStore] = None) -> Dict[str, Any]:
    """Empreintes des modules critiques + outils + politique d'axiomes.

    Une divergence de la liste blanche avec `lean_judge.AXIOMS_ALLOWED` est
    une violation de la TCB : ok=False (le juge aurait pu être élargi).
    """
    codes: List[str] = []
    notes: List[str] = []

    def hash_module(name: str) -> Tuple[str, Dict[str, Any]]:
        path = os.path.join(_HERE, name)
        digest, reason = sha256_file(path)
        if reason is not None:
            return name, {"sha256": None, "error": reason}
        return name, {"sha256": digest, "bytes": os.path.getsize(path)}

    workers = max(1, min(len(modules), os.cpu_count() or 1, 16))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        pairs = list(pool.map(hash_module, modules))
    files = {name: info for name, info in sorted(pairs)}
    for name, info in sorted(files.items()):
        if info.get("sha256") is None:
            codes.append("tcb_module_missing:" + name)

    judge_axioms = getattr(_lj, "AXIOMS_ALLOWED", None)
    if not isinstance(judge_axioms, (set, frozenset)) or frozenset(judge_axioms) != ALLOWED_AXIOMS:
        codes.append("axiom_allowlist_divergence")
    if tuple(_ir.WIDTHS) != GUARD_WIDTHS:
        codes.append("width_set_divergence")

    versions = tool_versions()
    if versions.get("lean") is None:
        notes.append("lean_absent")
    elif "4.28.0" not in versions["lean"]:
        notes.append("lean_version_unpinned")
    if versions.get("rustc") is None:
        notes.append("rustc_absent")
    if os.path.exists(os.path.join(_HERE, "omega_brain.py")):
        digest, reason = sha256_file(os.path.join(_HERE, "omega_brain.py"))
        if reason is None:
            files["omega_brain.py"] = {"sha256": digest,
                                       "bytes": os.path.getsize(os.path.join(_HERE, "omega_brain.py"))}

    payload = {
        "schema_version": GUARD_SCHEMA_VERSION,
        "files": files,
        "tools": versions,
        "policy": {"allowed_axioms": sorted(ALLOWED_AXIOMS),
                   "proof_kinds": sorted(PROOF_KINDS),
                   "proof_tactics": list(PROOF_TACTICS),
                   "required_lanes": REQUIRED_LANES,
                   "guard_widths": list(GUARD_WIDTHS)},
        "python": sys.version.split()[0],
        "codes": sorted(codes),
    }
    manifest = {
        "ok": not codes, "codes": codes, "notes": notes,
        "files": files, "tools": versions,
        "manifest_sha256": sha256_text(canonical_json(payload)),
        "payload": payload,
    }
    if store is not None:
        store.record_manifest(manifest)
    return manifest


def self_test() -> Dict[str, Any]:
    """Auto-contrôle différentiel natif/Python (désactive le natif si écart)."""
    samples: List[Tuple[Any, Any, Any, Any]] = []
    for width in NATIVE_WIDTHS:
        samples.append(([("add", 0, 0, 0, 0)], [0, 1], 1, width))
        samples.append(([("mul", 0, 2, 0, 0), ("xor", 3, 1, 0, 0)], [0, 1, 7], 1, width))
        samples.append(([("shl", 0, 2, 0, 3)], [0, 1, 3], 1, width))
        samples.append(([("add", 0, 9, 0, 0)], [0, 1], 1, width))
    rows = semantic_hashes_bulk(samples, threads=2)
    reference = [_python_item(s) for s in samples]
    ok = all(r["sha256"] == ref["sha256"] and r["ok"] == ref["ok"]
             and r["codes"] == ref["codes"] and r["cost"] == ref["cost"]
             and r["depth"] == ref["depth"] for r, ref in zip(rows, reference))
    return {"ok": ok, "native": native_available(), "samples": len(samples),
            "codes": list(_native_state["codes"])}