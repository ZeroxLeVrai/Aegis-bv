"""Aegis-bv — Empreinte de la chaîne de preuve et diagnostic d'installation.

Trois responsabilités, aucune autorité :
  1. `fingerprint()` : versions des outils, plateforme, version du projet ;
  2. `cache_salt()`  : sel à incorporer dans les clés de cache de verdict.
     Lean (`bv_decide`) et Bitwuzla (solveur SAT) participent au VERDICT :
     une entrée de cache produite par un autre outil ne doit jamais être
     crue. Un mismatch de sel donne un cache MISS, jamais un trust ;
  3. `self_test()`   : diagnostic honnête. Un outil absent est reporté
     ABSENT et ne fait pas échouer la commande ; seul un étage
     DISPONIBLE mais cassé est reporté FAIL.

Fail-soft total : aucune fonction de ce module ne lève vers l'appelant.
Ce module ne prouve RIEN et ne décide d'aucun statut : le juge reste
Lean 4 + audit `#print axioms`.

Python stdlib pur.
"""

import hashlib
import json
import os
import platform
import shutil
import subprocess

try:
    from ._version import __version__
except ImportError:  # contexte à plat (sys.path sur aegis_bv/, tests)
    from _version import __version__

__all__ = ["fingerprint", "cache_salt", "self_test", "reset"]

_VERSION_TIMEOUT_S = 15
_FP = None

# Outils qui participent au verdict mathématique. rustc/clang n'y sont
# PAS : ce sont des générateurs, ils ne décident d'aucun statut.
_VERDICT_TOOLS = ("aegis", "lean", "bitwuzla")

_SALT_UNAVAILABLE = "toolchain-unavailable"


def reset():
    """Vide le mémo d'empreinte (usage tests / après installation d'outil)."""
    global _FP
    _FP = None


def _version_line(cmd):
    """Première ligne non vide de stdout/stderr, ou None. Ne lève jamais."""
    if not cmd:
        return None
    exe = shutil.which(cmd[0])
    if exe is None:
        return None
    try:
        r = subprocess.run([exe] + list(cmd[1:]),
                           capture_output=True, text=True,
                           timeout=_VERSION_TIMEOUT_S)
    except (OSError, subprocess.SubprocessError, ValueError):
        return None
    out = (r.stdout or "") + (r.stderr or "")
    for line in out.splitlines():
        line = line.strip()
        if line:
            return line
    return None


def _bitwuzla_version():
    """Version du module Python bitwuzla, ou None s'il est absent."""
    try:
        import bitwuzla
    except Exception:
        return None
    v = getattr(bitwuzla, "__version__", None)
    if v:
        return str(v)
    for attr in ("version", "get_version"):
        fn = getattr(bitwuzla, attr, None)
        if callable(fn):
            try:
                got = fn()
            except Exception:
                continue
            if got:
                return str(got)
    return "present"


def fingerprint(refresh=False):
    """Empreinte de l'environnement. Outil absent -> valeur None (honnête).

    Le résultat est mis en mémo par processus : les versions d'outils ne
    changent pas pendant un run, et le sel de cache doit rester stable
    pour que les clés restent comparables dans le même processus.
    """
    global _FP
    if _FP is None or refresh:
        _FP = {
            "aegis": __version__,
            "python": platform.python_version(),
            "machine": platform.machine() or "unknown",
            "system": platform.system() or "unknown",
            "lean": _version_line(["lean", "--version"]),
            "rustc": _version_line(["rustc", "--version"]),
            "clang": _version_line(["clang", "--version"]),
            "bitwuzla": _bitwuzla_version(),
            "emulated": os.environ.get("AEGIS_EMULATED") == "1",
        }
    return dict(_FP)


def cache_salt():
    """Sel hexadécimal 16 caractères pour les clés de cache de verdict.

    Couvre la version du projet et les outils de VERDICT. Ne couvre pas
    rustc/clang (générateurs). Si l'empreinte est indisponible, retourne
    une constante explicite : les clés restent stables dans le processus
    et différentes de toute empreinte réelle.
    """
    try:
        fp = fingerprint()
        payload = {k: fp.get(k) for k in _VERDICT_TOOLS}
        text = json.dumps(payload, sort_keys=True, separators=(",", ":"))
        return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]
    except Exception:
        return _SALT_UNAVAILABLE


def _import_pipeline():
    try:
        import pipeline as mod
        return mod
    except ImportError:
        pass
    try:
        from aegis_bv import pipeline as mod
        return mod
    except Exception:
        return None


def _import_ir():
    try:
        import ir as mod
        return mod
    except ImportError:
        pass
    try:
        from aegis_bv import ir as mod
        return mod
    except Exception:
        return None


def _check_proof_pipeline(fp, record):
    """Chaîne complète sur mul73, UNIQUEMENT si Lean est présent.

    Sans Lean, aucun livrable n'est possible (fail-closed) : on rapporte
    ABSENT, pas FAIL. Avec Lean, on exige un PROVED réel et un coût
    strictement inférieur à celui de la spec.
    """
    if fp.get("lean") is None:
        record("pipeline mul73", "ABSENT", "Lean absent — chaîne non testable")
        return
    pipeline = _import_pipeline()
    ir = _import_ir()
    if pipeline is None or ir is None:
        record("pipeline mul73", "FAIL", "modules pipeline/ir introuvables")
        return
    try:
        spec = ir.parse_spec_ir("mul:0,4")
        spec_cost = ir.prog_cost(spec)
        res = pipeline.optimize(spec, [0, 1, 3, 73], 1,
                                name="selftest",
                                max_cost=4,
                                smt_instrs=0,
                                node_budget=5_000_000,
                                engine_threads=1,
                                race=False,
                                use_cache=False,
                                verbose=False,
                                lean="inline")
        status = (res or {}).get("status")
        cost = (res or {}).get("cost")
        good = (status == "PROVED" and cost is not None and cost < spec_cost)
        record("pipeline mul73", "OK" if good else "FAIL",
               "status=%s cost=%s spec_cost=%s" % (status, cost, spec_cost))
    except Exception as exc:
        record("pipeline mul73", "FAIL",
               "%s: %s" % (type(exc).__name__, exc))


def self_test(emit=print):
    """Diagnostic honnête de l'installation. Retourne 0 ou 2.

    0 : tous les étages DISPONIBLES passent (les absents sont reportés).
    2 : au moins un étage disponible est cassé.
    """
    ok = True

    def record(name, status, detail=""):
        nonlocal ok
        if status == "FAIL":
            ok = False
        emit("  %-24s %-7s %s" % (name, status, detail))

    emit("Aegis-bv %s — self-test" % __version__)
    fp = fingerprint(refresh=True)
    record("python", "OK", fp["python"])
    record("plateforme", "OK",
           "%s/%s%s" % (fp["system"], fp["machine"],
                        " (émulé)" if fp["emulated"] else ""))
    record("rustc", "OK" if fp["rustc"] else "ABSENT", fp["rustc"] or "")
    record("lean 4", "OK" if fp["lean"] else "ABSENT", fp["lean"] or "")
    record("clang", "OK" if fp["clang"] else "ABSENT", fp["clang"] or "")
    record("bitwuzla", "OK" if fp["bitwuzla"] else "ABSENT",
           str(fp["bitwuzla"] or ""))

    _check_proof_pipeline(fp, record)

    emit("  %-24s %-7s %s" % ("sel de cache", "OK", cache_salt()))
    emit("  self-test : %s" % ("OK" if ok else "ÉCHEC"))
    return 0 if ok else 2


if __name__ == "__main__":
    import sys
    sys.exit(self_test())
