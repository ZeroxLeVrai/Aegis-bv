"""Aegis-bv V18 — Juge final Lean 4 (bv_decide) + audit d'axiomes, multi-largeur.

B5 (preuves paramétriques) — RIGUEUR : `bv_decide` est MONO-LARGEUR ; il ne
prouve pas `∀ (w : Nat), … BitVec w`. `build_polymorphic_lean` émet tout de même
la tentative paramétrique ; `certify_polymorphic` la rejoue et ne rapporte OK
que si Lean l'accepte réellement. À défaut, `certify_widths` prouve la règle
sur chaque largeur concrète et rend la LISTE des largeurs prouvées — jamais
une universalité revendiquée sans preuve.

Aucune variable globale mutable — LeanConfig immuable passée localement.
width=64 : signatures et théorèmes identiques à la V13 (lean_sha du cache).
"""

import os
import re
import subprocess
import time

from ir import LeanConfig  # noqa: F401  (ré-export : source de vérité unique)

LEAN_VERSION = "leanprover/lean4:v4.28.0"
PROOF_WIDTHS = (8, 16, 32, 64, 128)

AXIOMS_ALLOWED = {"propext", "Classical.choice", "Quot.sound",
                  "Lean.ofReduceBool", "Lean.trustCompiler"}

LEAN_HEADER = """-- ═══════════════════════════════════════════════════════════════════
-- Aegis-bv V18 — Suite certifiée générée automatiquement (outil généraliste)
-- Juge final : Lean 4, `bv_decide` natif, zéro Mathlib, zéro sorry.
-- Audit `#print axioms` : liste blanche stricte.
-- ═══════════════════════════════════════════════════════════════════
import Std.Tactic.BVDecide
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
"""


def build_lean(name, target_lean, cand_lean, arity, width=64):
    """Théorème d'équivalence candidat == spec, prouvé par bv_decide."""
    sig = f"(x : BitVec {width})" if arity == 1 else f"(x y : BitVec {width})"
    call_c = f"{name}_cand x" if arity == 1 else f"{name}_cand x y"
    call_t = f"{name}_targ x" if arity == 1 else f"{name}_targ x y"
    d_targ = f"def {name}_targ {sig} : BitVec {width} := {target_lean}"
    d_cand = f"def {name}_cand {sig} : BitVec {width} := {cand_lean}"
    thm = (f"theorem {name} {sig} : {call_c} = {call_t} := by\n"
           f"simp only [{name}_cand, {name}_targ] <;> bv_decide\n")
    return (LEAN_HEADER + "\n" + d_targ + "\n" + d_cand + "\n" + thm
            + f"\n#print axioms {name}\n")


def build_polymorphic_lean(name, target_lean, cand_lean, arity):
    """B5 : tentative de théorème GÉNÉRIQUE ∀ (w : Nat).

    Les expressions doivent être indépendantes de la largeur (aucune constante
    littérale dépendant de w). `bv_decide` ne sait pas traiter une largeur
    symbolique : cette tentative ÉCHOUE le plus souvent — c'est attendu et
    rapporté honnêtement par certify_polymorphic (jamais converti en succès).
    """
    sig = f"(w : Nat) (x : BitVec w)" if arity == 1 \
        else f"(w : Nat) (x y : BitVec w)"
    call_c = f"{name}_cand w x" if arity == 1 else f"{name}_cand w x y"
    call_t = f"{name}_targ w x" if arity == 1 else f"{name}_targ w x y"
    d_targ = f"def {name}_targ {sig} : BitVec w := {target_lean}"
    d_cand = f"def {name}_cand {sig} : BitVec w := {cand_lean}"
    thm = (f"theorem {name} {sig} : {call_c} = {call_t} := by\n"
           f"simp only [{name}_cand, {name}_targ] <;> bv_decide\n")
    return (LEAN_HEADER + "\n" + d_targ + "\n" + d_cand + "\n" + thm
            + f"\n#print axioms {name}\n")


def build_suite(entries, width=64):
    """Suite complète : entries = [(name, target_lean, cand_lean, arity, meta)]."""
    out = [LEAN_HEADER]
    for name, targ, cand, arity, meta in entries:
        sig = f"(x : BitVec {width})" if arity == 1 else f"(x y : BitVec {width})"
        call_c = f"{name}_cand x" if arity == 1 else f"{name}_cand x y"
        call_t = f"{name}_targ x" if arity == 1 else f"{name}_targ x y"
        out.append(f"\n-- {name}  [{meta}]\n"
                   f"def {name}_targ {sig} : BitVec {width} := {targ}\n"
                   f"def {name}_cand {sig} : BitVec {width} := {cand}\n"
                   f"theorem {name} {sig} : {call_c} = {call_t} := by\n"
                   f"simp only [{name}_cand, {name}_targ] <;> bv_decide\n"
                   f"#print axioms {name}\n")
    return "\n".join(out)


def audit_axioms(out):
    """Liste blanche : rejet de sorryAx et de tout axiome hors liste."""
    if "sorryAx" in out:
        return (False, ["sorryAx"])
    if "does not depend on any axioms" in out:
        return (True, [])
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", out)
    if not m:
        return (False, None)
    axs = [a.strip() for a in m.group(1).split(",") if a.strip()]
    bad = [a for a in axs if a not in AXIOMS_ALLOWED]
    return (len(bad) == 0, bad)


def _extract_var(text, var):
    for pat in (rf"{var}\s*=\s*0x([0-9a-fA-F]+)(?:#\d+)?",
                rf"{var}\s*:=\s*0x([0-9a-fA-F]+)"):
        m = re.search(pat, text, re.IGNORECASE)
        if m:
            try:
                return int(m.group(1), 16)
            except ValueError:
                pass
    return None


def extract_cex(text, arity):
    x = _extract_var(text, "x")
    if x is None:
        return None
    y = _extract_var(text, "y") if arity == 2 else 0
    return (x, y or 0)


def run_lean(lean_code, path, arity=1, keep=False, timeout=300):
    """Retourne (status, info, temps). Status ∈ {OK, CEX, TIMEOUT, FAIL, NO_LEAN}."""
    t0 = time.time()
    try:
        with open(path, "w") as f:
            f.write(lean_code)
        r = subprocess.run(["lean", path], capture_output=True, text=True,
                           timeout=timeout)
    except FileNotFoundError:
        return ("NO_LEAN", "lean introuvable (PATH ?)", 0.0)
    except subprocess.TimeoutExpired:
        return ("TIMEOUT", None, time.time() - t0)
    finally:
        if not keep and os.path.exists(path):
            try:
                os.remove(path)
            except OSError:
                pass
    dt = time.time() - t0
    out = (r.stdout or "") + "\n" + (r.stderr or "")
    low = out.lower()
    if "deterministic timeout" in low or "maxheartbeats" in low or "interrupt" in low:
        return ("TIMEOUT", out[-500:], dt)
    cex = extract_cex(out, arity)
    if cex is not None:
        return ("CEX", cex, dt)
    if r.returncode != 0 or "error" in low:
        return ("FAIL", out[-800:], dt)
    ok, bad = audit_axioms(out)
    if not ok:
        return ("FAIL", "audit axiomes : " + str(bad)[:300], dt)
    return ("OK", out, dt)


def certify(name, target_lean, cand_lean, arity, path=None, timeout=300, width=64):
    """Un seul théorème : (status, info, dt)."""
    if path is None:
        path = os.path.join(os.getcwd(), f"aegis_{name}.lean")
    return run_lean(build_lean(name, target_lean, cand_lean, arity, width),
                    path, arity, timeout=timeout)


def certify_polymorphic(name, target_lean, cand_lean, arity, path=None, timeout=180):
    """B5 : tente la preuve GÉNÉRIQUE. OK seulement si Lean l'accepte vraiment."""
    if path is None:
        path = os.path.join(os.getcwd(), f"aegis_poly_{name}.lean")
    return run_lean(build_polymorphic_lean(name, target_lean, cand_lean, arity),
                    path, arity, timeout=timeout)


def certify_widths(name, target_for, cand_for, arity, widths=PROOF_WIDTHS,
                   dirpath=None, timeout=180):
    """B5 : prouve la règle sur chaque largeur ; rend la LISTE prouvée.

    target_for(width) / cand_for(width) émettent les expressions à cette
    largeur. Aucune universalité n'est revendiquée : seules les largeurs
    réellement prouvées sont retournées.
    """
    proved = []
    dirpath = dirpath or os.getcwd()
    for w in widths:
        code = build_lean(f"{name}_w{w}", target_for(w), cand_for(w), arity, width=w)
        path = os.path.join(dirpath, f"aegis_{name}_w{w}.lean")
        st, _info, _dt = run_lean(code, path, arity, timeout=timeout)
        if st == "OK":
            proved.append(w)
    return proved


def certify_suite(entries, path, timeout=600, width=64):
    """entries = [(name, targ, cand, arity, meta)] → (status, info, dt)."""
    return run_lean(build_suite(entries, width), path, arity=1, keep=True,
                    timeout=timeout)


def certify_batch(entries, path, timeout=600, width=64):
    """N théorèmes en UNE invocation Lean. entries = [(name, targ, cand, arity)].
    Retourne ({name: (status, info, dt)}, code, dt_global)."""
    metas = ["batch"] * len(entries)
    built = [(n, t, c, a, m) for (n, t, c, a), m in zip(entries, metas)]
    code = build_suite(built, width)
    t0 = time.time()
    try:
        with open(path, "w") as f:
            f.write(code)
        r = subprocess.run(["lean", path], capture_output=True, text=True,
                           timeout=timeout)
    except FileNotFoundError:
        return ({n: ("NO_LEAN", "lean introuvable (PATH ?)", 0.0)
                 for n, _, _, _ in entries}, code, 0.0)
    except subprocess.TimeoutExpired:
        return ({n: ("TIMEOUT", None, time.time() - t0)
                 for n, _, _, _ in entries}, code, time.time() - t0)
    dt = time.time() - t0
    out = (r.stdout or "") + "\n" + (r.stderr or "")
    low = out.lower()
    results = {}
    for (name, _t, _c, arity) in entries:
        if "deterministic timeout" in low or "maxheartbeats" in low:
            results[name] = ("TIMEOUT", out[-500:], dt)
            continue
        m = re.search(rf"'{name}' does not depend on any axioms", out)
        m2 = re.search(rf"'{name}' depends on axioms:\s*\[([^\]]*)\]", out)
        if m is not None:
            results[name] = ("OK", name, dt)
        elif m2 is not None:
            axs = [a.strip() for a in m2.group(1).split(",") if a.strip()]
            bad = [a for a in axs if a not in AXIOMS_ALLOWED]
            results[name] = (("OK", name, dt) if not bad
                             else ("FAIL", "audit axiomes : " + str(bad)[:200], dt))
        else:
            k = out.find(name)
            results[name] = ("FAIL",
                             (out[max(0, k - 200):k + 300] if k >= 0
                              else out[-500:]), dt)
    return (results, code, dt)
