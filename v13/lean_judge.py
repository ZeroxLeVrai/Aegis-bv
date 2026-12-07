"""V13 — Juge final Lean 4 (bv_decide) + audit d'axiomes en liste blanche.

Chantier 4 : aucune variable globale mutable — la configuration d'émission
est une `LeanConfig` immuable (définie dans ir.py) passée localement.

Références :
- leanprover/lean4 (Std.Tactic.BVDecide) : vérification par bit-blasting +
  certificats LRAT revérifiés dans le noyau Lean.
- lambdaclass/truth_research (OptiSat) : un candidat n'est JAMAIS cru sur
  parole, le juge final tranche.
"""

import os
import re
import subprocess
import time

from ir import LeanConfig  # noqa: F401  (ré-export : source de vérité unique)

LEAN_VERSION = "leanprover/lean4:v4.28.0"

AXIOMS_ALLOWED = {"propext", "Classical.choice", "Quot.sound",
                  "Lean.ofReduceBool", "Lean.trustCompiler"}

LEAN_HEADER = """-- ═══════════════════════════════════════════════════════════════════
-- V13 — Suite certifiée générée automatiquement (outil généraliste)
-- Juge final : Lean 4, `bv_decide` natif, zéro Mathlib, zéro sorry.
-- Audit `#print axioms` : liste blanche stricte.
-- ═══════════════════════════════════════════════════════════════════
import Std.Tactic.BVDecide
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
"""


def build_lean(name, target_lean, cand_lean, arity):
    """Théorème d'équivalence candidat == spec, prouvé par bv_decide."""
    sig = "(x : BitVec 64)" if arity == 1 else "(x y : BitVec 64)"
    call_c = f"{name}_cand x" if arity == 1 else f"{name}_cand x y"
    call_t = f"{name}_targ x" if arity == 1 else f"{name}_targ x y"
    d_targ = f"def {name}_targ {sig} : BitVec 64 := {target_lean}"
    d_cand = f"def {name}_cand {sig} : BitVec 64 := {cand_lean}"
    thm = f"theorem {name} {sig} : {call_c} = {call_t} := by\n  simp only [{name}_cand, {name}_targ] <;> bv_decide\n"
    return LEAN_HEADER + "\n" + d_targ + "\n" + d_cand + "\n\n" + thm + f"\n#print axioms {name}\n"


def build_suite(entries):
    """Suite complète : entries = [(name, target_lean, cand_lean, arity, meta_str)]."""
    out = [LEAN_HEADER]
    for name, targ, cand, arity, meta in entries:
        sig = "(x : BitVec 64)" if arity == 1 else "(x y : BitVec 64)"
        call_c = f"{name}_cand x" if arity == 1 else f"{name}_cand x y"
        call_t = f"{name}_targ x" if arity == 1 else f"{name}_targ x y"
        out.append(f"\n-- {name}  [{meta}]\n"
                   f"def {name}_targ {sig} : BitVec 64 := {targ}\n"
                   f"def {name}_cand {sig} : BitVec 64 := {cand}\n\n"
                   f"theorem {name} {sig} : {call_c} = {call_t} := by\n  simp only [{name}_cand, {name}_targ] <;> bv_decide\n\n"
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
    for pat in (rf"{var}\s*=\s*0x([0-9a-fA-F]+)#64", rf"{var}\s*=\s*0x([0-9a-fA-F]+)",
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
        r = subprocess.run(["lean", path], capture_output=True, text=True, timeout=timeout)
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


def certify(name, target_lean, cand_lean, arity, path=None, timeout=300):
    """Un seul théorème : (status, info, dt).
    En cas de FAIL (API Lean non supportée), le pipeline ré-émet l'IR avec
    `LeanConfig(use_slt=False, use_sshr=False)` (immuable, chantier 4) et
    rappelle run_lean directement."""
    if path is None:
        path = os.path.join(os.getcwd(), f"v13_{name}.lean")
    return run_lean(build_lean(name, target_lean, cand_lean, arity), path, arity,
                    timeout=timeout)


def certify_suite(entries, path, timeout=600):
    """entries = [(name, targ, cand, arity, meta)] → (status, info, dt)."""
    return run_lean(build_suite(entries), path, arity=1, keep=True, timeout=timeout)


def certify_batch(entries, path, timeout=600):
    """Vérifie N théorèmes en UNE invocation de Lean (le démarrage de Lean,
    ~1,5 s, est amorti). entries = [(name, targ, cand, arity)].
    Retourne ({name: (status, info, dt)}, code, dt_global).
    Parsing par théorème : `#print axioms {name}` en sortie + audit liste
    blanche ; toute erreur citant le nom → FAIL pour ce théorème seul."""
    metas = ["batch"] * len(entries)
    built = [(n, t, c, a, m) for (n, t, c, a), m in zip(entries, metas)]
    code = build_suite(built)
    t0 = time.time()
    try:
        with open(path, "w") as f:
            f.write(code)
        r = subprocess.run(["lean", path], capture_output=True, text=True,
                           timeout=timeout)
    except FileNotFoundError:
        return ({n: ("NO_LEAN", "lean introuvable (PATH ?)", 0.0) for n, _, _, _ in entries}, code, 0.0)
    except subprocess.TimeoutExpired:
        return ({n: ("TIMEOUT", None, time.time() - t0) for n, _, _, _ in entries}, code, time.time() - t0)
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
            # erreur locale : bloc d'erreur citant le théorème
            k = out.find(name)
            results[name] = ("FAIL", (out[max(0, k - 200):k + 300] if k >= 0 else out[-500:]), dt)
    return (results, code, dt)
