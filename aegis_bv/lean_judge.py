"""Aegis-bv — Juge final Lean 4 (bv_decide) + audit d'axiomes, multi-largeur.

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

_NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*\Z")


def _validate_name(name):
    if not isinstance(name, str) or _NAME_RE.fullmatch(name) is None:
        raise ValueError(f"nom de théorème Lean invalide : {name!r}")
    return name


def _axiom_report(out, name):
    """Accepte exactement un rapport #print axioms pour le théorème demandé."""
    name = _validate_name(name)
    escaped = re.escape(name)
    no_axioms = re.findall(
        rf"'{escaped}' does not depend on any axioms", out)
    with_axioms = re.findall(
        rf"'{escaped}' depends on axioms:\s*\[([^\]]*)\]", out)
    if len(no_axioms) + len(with_axioms) != 1:
        return False, "rapport d'axiomes absent ou dupliqué"
    if no_axioms:
        return True, []
    axioms = [a.strip() for a in with_axioms[0].split(",") if a.strip()]
    if "sorryAx" in axioms or "sorryAx" in out:
        return False, ["sorryAx"]
    forbidden = [a for a in axioms if a not in AXIOMS_ALLOWED]
    return (not forbidden), forbidden


LEAN_HEADER = """-- ═══════════════════════════════════════════════════════════════════
-- Aegis-bv — Suite certifiée générée automatiquement (outil généraliste)
-- Juge final : Lean 4, `bv_decide` natif, zéro Mathlib, zéro sorry.
-- Audit `#print axioms` : liste blanche stricte.
-- ═══════════════════════════════════════════════════════════════════
import Std.Tactic.BVDecide
-- V24 : 4M heartbeats — les chaînes const_mul à soustractions modulaires
-- (mul105, mul315) dépassaient 1M en mode inline ; aucune preuve affaiblie :
-- bv_decide reste le juge complet, seul le budget de calcul Lean augmente.
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
"""

# V24 : config bv_decide RENFORCÉE (escalade uniquement). Preuve standard
# d'abord (byte-compatible V13) ; en cas d'échec SAT/heartbeats, reprise
# avec timeout SAT étendu + normalisation AC (mul105/mul315). Le juge reste
# bv_decide intégral — on ne fait qu'augmenter ses budgets.
BV_BOOST_CFG = "{ timeout := 120, acNf := true }"


def _tactic(boost):
    return f"bv_decide (config := {BV_BOOST_CFG})" if boost else "bv_decide"


# V25.1 — chemin de preuve « nat » (constdiv) : bv_decide NE PEUT PAS prouver
# mulhu-vs-udiv (le produit 2w bits fait exploser le bit-blasting SAT, même à
# 120 s). Preuve validée par sondes Lean réelles : transfert `toNat` + arithmé-
# tique linéaire `omega` (Presburger), qui traite udiv/urem/mulhu exactement.
# Fail-closed : ce chemin ne se déclenche QUE sur une spec contenant udiv/urem
# (ou un candidat mulhu) ; toute autre spec garde le code bv_decide octet par
# octet (compatibilité lean_sha des caches V13-V24).
_NAT_SIMP = ("BitVec.toNat_udiv, BitVec.toNat_umod, BitVec.toNat_mul, "
             "BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_or, "
             "BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, "
             "Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod, "
             "Nat.or_self")

_LIT_BV_RE = re.compile(r"\((\d+) : BitVec (\d+)\)")
# multiplicateur du mulhu : littéral OU `(BitVec.ofNat w M).toNat` (forme
# émise pour les candidats urem, où le magic est référencé par registre)
_STRIP_RES = (
    re.compile(r"(\w+)\.toNat \* (\d+) / (\d+)"),
    re.compile(r"(\w+)\.toNat \* \(BitVec\.ofNat \d+ (\d+)\)\.toNat / (\d+)"),
)


def _natize(lean):
    """`(LIT : BitVec w)` → `(BitVec.ofNat w LIT)` : le littéral `OfNat`
    (instance) ne se réduit PAS via `BitVec.toNat_ofNat` (sondé sur Lean
    4.28) ; la forme `ofNat` explicite, elle, se réduit par simp."""
    return _LIT_BV_RE.sub(r"(BitVec.ofNat \2 \1)", lean)


def _needs_nat_proof(targ, cand):
    return "/" in targ or "%" in targ or ".toNat *" in cand


def _auto_strips(cand_nat):
    """Strips `% W` des termes mulhu (a.toNat * M / W) — émis en `have` +
    `try rw` : omega n'utilise JAMAIS une égalité de strip restée en
    hypothèse (sondes passe 8), il faut la RÉÉCRIRE sur le but. `try` :
    pattern absent du but (déjà réduit par simp) → sans effet."""
    lines, seen = [], set()
    for rx in _STRIP_RES:
        for m in rx.finditer(cand_nat):
            var, mul, div = m.group(1), m.group(2), m.group(3)
            key = (var, mul, div)
            if key in seen:
                continue
            seen.add(key)
            t = f"({var}.toNat * {mul} / {div})"
            i = len(seen)
            lines.append(f"  have hst{i} : {t} % {div} = {t} := by omega")
            lines.append(f"  try rw [hst{i}]")
    return lines


def _nat_thm(name, sig, call_c, call_t, width, arity, cand_nat, nat_facts):
    block = [f"  have hlt : x.toNat < 2 ^ {width} := x.isLt"]
    if arity == 2:
        block.append(f"  have hlt2 : y.toNat < 2 ^ {width} := y.isLt")
    block.extend(_auto_strips(cand_nat))
    block.extend("  " + ln for fact in (nat_facts or [])
                 for ln in fact.splitlines())
    block.append("  try omega")
    lines = [f"theorem {name} {sig} : {call_c} = {call_t} := by",
             "  apply BitVec.eq_of_toNat_eq",
             f"  simp only [{name}_cand, {name}_targ, {_NAT_SIMP}]",
             # all_goals : simp peut clore le but seul (x/8 → x >>> 3) — un
             # `have` hors but leverait « No goals » (diag passe 11, div8).
             "  all_goals"]
    lines.extend("  " + ln if i == 0 else "  " + ln
                 for i, ln in enumerate(block))
    return "\n".join(lines) + "\n"


def build_lean(name, target_lean, cand_lean, arity, width=64, boost=False,
               nat_facts=None):
    """Théorème d'équivalence candidat == spec, prouvé par bv_decide.
    boost=True : config SAT étendue + acNf (escalade V24, mul105/mul315).
    nat_facts : lemmes `have … := by omega` du chemin nat (constdiv) —
    prioritaire dès que la spec/candidat contient udiv/urem/mulhu."""
    _validate_name(name)
    sig = f"(x : BitVec {width})" if arity == 1 else f"(x y : BitVec {width})"
    call_c = f"{name}_cand x" if arity == 1 else f"{name}_cand x y"
    call_t = f"{name}_targ x" if arity == 1 else f"{name}_targ x y"
    if nat_facts or _needs_nat_proof(target_lean, cand_lean):
        targ_n, cand_n = _natize(target_lean), _natize(cand_lean)
        d_targ = f"def {name}_targ {sig} : BitVec {width} := {targ_n}"
        d_cand = f"def {name}_cand {sig} : BitVec {width} := {cand_n}"
        thm = _nat_thm(name, sig, call_c, call_t, width, arity, cand_n,
                       nat_facts)
        return (LEAN_HEADER + "\nset_option maxRecDepth 1000000\n\n"
                + d_targ + "\n" + d_cand + "\n" + thm
                + f"\n#print axioms {name}\n")
    else:
        d_targ = f"def {name}_targ {sig} : BitVec {width} := {target_lean}"
        d_cand = f"def {name}_cand {sig} : BitVec {width} := {cand_lean}"
        thm = (f"theorem {name} {sig} : {call_c} = {call_t} := by\n"
               f"simp only [{name}_cand, {name}_targ] <;> {_tactic(boost)}\n")
    return (LEAN_HEADER + "\n" + d_targ + "\n" + d_cand + "\n" + thm
            + f"\n#print axioms {name}\n")


def build_polymorphic_lean(name, target_lean, cand_lean, arity):
    """B5 : tentative de théorème GÉNÉRIQUE ∀ (w : Nat).

    Les expressions doivent être indépendantes de la largeur (aucune constante
    littérale dépendant de w). `bv_decide` ne sait pas traiter une largeur
    symbolique : cette tentative ÉCHOUE le plus souvent — c'est attendu et
    rapporté honnêtement par certify_polymorphic (jamais converti en succès).
    """
    _validate_name(name)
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


def build_suite(entries, width=64, boost=False):
    """Suite complète : entries = [(name, target_lean, cand_lean, arity, meta)].

    boost=True : tactique renforcée (config SAT étendue + acNf, cf.
    build_lean) — relance de re-vérification finale quand la preuve
    standard a échoué par épuisement du solveur SAT interne."""
    names = [entry[0] for entry in entries]
    for name in names:
        _validate_name(name)
    if len(names) != len(set(names)):
        raise ValueError("noms de théorèmes dupliqués dans build_suite")
    out = [LEAN_HEADER]
    tactic = _tactic(boost)
    for name, targ, cand, arity, meta in entries:
        facts = meta.get("nat_facts") if isinstance(meta, dict) else None
        comment = meta if isinstance(meta, str) else \
            str(meta.get("comment", "batch"))
        sig = f"(x : BitVec {width})" if arity == 1 else f"(x y : BitVec {width})"
        call_c = f"{name}_cand x" if arity == 1 else f"{name}_cand x y"
        call_t = f"{name}_targ x" if arity == 1 else f"{name}_targ x y"
        if facts is not None or _needs_nat_proof(targ, cand):
            targ_n, cand_n = _natize(targ), _natize(cand)
            thm = _nat_thm(name, sig, call_c, call_t, width, arity, cand_n,
                           facts)
            out.append(f"\nset_option maxRecDepth 1000000\n"
                       f"-- {name}  [{comment}]\n"
                       f"def {name}_targ {sig} : BitVec {width} := {targ_n}\n"
                       f"def {name}_cand {sig} : BitVec {width} := {cand_n}\n"
                       + thm +
                       f"#print axioms {name}\n")
            continue
        out.append(f"\n-- {name}  [{comment}]\n"
                   f"def {name}_targ {sig} : BitVec {width} := {targ}\n"
                   f"def {name}_cand {sig} : BitVec {width} := {cand}\n"
                   f"theorem {name} {sig} : {call_c} = {call_t} := by\n"
                   f"simp only [{name}_cand, {name}_targ] <;> {tactic}\n"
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


def certify(name, target_lean, cand_lean, arity, path=None, timeout=300,
            width=64, nat_facts=None):
    """Un seul théorème : (status, info, dt).

    V24 : escalade honnête — si la preuve standard échoue par épuisement du
    solveur SAT interne (timeout SAT ou heartbeats), on RETENTE une fois
    avec la config renforcée (timeout 120s + acNf). Jamais de statut OK
    sans preuve bv_decide complète. V25.1 : chemin nat (constdiv, omega) —
    pas d'escalade boost sur ce chemin (omega ne dépend pas du SAT)."""
    if path is None:
        path = os.path.join(os.getcwd(), f"aegis_{name}.lean")
    nat = _needs_nat_proof(target_lean, cand_lean)
    st, info, dt = run_lean(
        build_lean(name, target_lean, cand_lean, arity, width,
                   nat_facts=nat_facts),
        path, arity, timeout=timeout)
    if (not nat and st in ("TIMEOUT", "FAIL")
            and _is_solver_exhaustion(info)):
        st2, info2, dt2 = run_lean(
            build_lean(name, target_lean, cand_lean, arity, width, boost=True),
            path, arity, timeout=max(timeout, 180))
        return st2, info2, dt + dt2
    return st, info, dt


def _is_solver_exhaustion(info):
    """True si l'échec provient d'un épuisement du solveur SAT/heartbeats
    (et non d'une erreur de preuve) — condition stricte d'escalade."""
    if not isinstance(info, str):
        return False
    low = info.lower()
    return ("sat solver timed out" in low
            or "maxheartbeats" in low
            or "deterministic timeout" in low)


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
    """N théorèmes en une invocation Lean ; fail-closed sur le code retour."""
    if not entries:
        return ({}, build_suite([], width), 0.0)

    names = [entry[0] for entry in entries]
    for name in names:
        _validate_name(name)
    if len(names) != len(set(names)):
        raise ValueError("noms de théorèmes dupliqués dans certify_batch")

    built = [(n, t, c, a, "batch") for (n, t, c, a) in entries]
    code = build_suite(built, width)
    t0 = time.time()
    try:
        with open(path, "w", encoding="utf-8") as f:
            f.write(code)
        r = subprocess.run(
            ["lean", path], capture_output=True, text=True, timeout=timeout)
    except FileNotFoundError:
        dt = time.time() - t0
        return ({n: ("NO_LEAN", "lean introuvable (PATH ?)", dt)
                 for n in names}, code, dt)
    except subprocess.TimeoutExpired:
        dt = time.time() - t0
        return ({n: ("TIMEOUT", None, dt) for n in names}, code, dt)
    except OSError as exc:
        dt = time.time() - t0
        return ({n: ("FAIL", f"erreur E/S Lean : {exc}", dt)
                 for n in names}, code, dt)

    dt = time.time() - t0
    out = (r.stdout or "") + "\n" + (r.stderr or "")
    if r.returncode != 0 or re.search(
            r"(?im)^\s*(?:error|fatal error):", out):
        reason = f"Lean returncode={r.returncode}: {out[-700:]}"
        return ({n: ("FAIL", reason, dt) for n in names}, code, dt)
    if "sorryAx" in out:
        return ({n: ("FAIL", "sorryAx détecté dans la sortie Lean", dt)
                 for n in names}, code, dt)
    if "deterministic timeout" in out.lower() or "maxheartbeats" in out.lower():
        return ({n: ("TIMEOUT", out[-700:], dt) for n in names}, code, dt)

    results = {}
    for name in names:
        ok, detail = _axiom_report(out, name)
        results[name] = (("OK", name, dt) if ok else
                         ("FAIL", f"audit axiomes : {detail}", dt))
    return (results, code, dt)
