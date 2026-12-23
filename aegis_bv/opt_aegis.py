"""0.4.4 roadmap 2 — point d'entrée opt-aegis : passe module LLVM IR complet.

Traite un module .ll MULTI-FONCTIONS : chaque DAG pur de calcul (donnée ou
contrôle-plat) est isolé par le scanner (les constructions à effet de bord
ou à sémantique non modélisée — load/store/call/alloca, getelementptr/ptr,
phi à N prédécesseurs, switch/invoke — servent de BARRIÈRES et sont
ignorées avec un motif explicite), optimisé par le pipeline complet, puis
réécrit IN-PLACE après preuve Lean 4 (fail-closed : un bloc non prouvé
reste strictement inchangé). Le module résultant est validé par
`opt -passes=verify` quand LLVM est installé (fail-soft : sans `opt`, le
statut de vérification est honnêtement SKIP_NO_OPT ; en cas d'échec de
vérification, le module ORIGINAL est rendu — jamais un module invalide).
"""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile


def _sanitize_func_name(fname):
    return re.sub(r"[^A-Za-z0-9_]", "_", fname) or "f"


def llvm_verify(text, timeout=60):
    """Vérifie la cohérence SSA du module via `opt -passes=verify`.

    Retourne "OK", "FAIL", ou "SKIP_NO_OPT" (LLVM absent — fail-soft)."""
    opt = shutil.which("opt")
    if not opt:
        return "SKIP_NO_OPT"
    fd, path = tempfile.mkstemp(prefix="aegis_verify_", suffix=".ll")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(text)
        try:
            r = subprocess.run(
                [opt, "-passes=verify", "-disable-output", path],
                capture_output=True, text=True, timeout=timeout)
        except (subprocess.TimeoutExpired, OSError):
            return "FAIL"
        return "OK" if r.returncode == 0 else "FAIL"
    finally:
        if os.path.exists(path):
            os.remove(path)


def _merge_blocks(blocks, ast_blocks):
    """Fusionne les blocs du scanner et du parseur AST. 0.4.8 : les blocs
    CFG (losanges/boucles levés, src="cfg") couvrent des zones multi-blocs
    que le scanner ne voit qu'en fragments — un bloc scanner chevauchant
    une zone CFG est ÉCARTÉ (la zone entière est optimisée d'un bloc) ;
    entre un bloc scanner et un bloc AST simple, le scanner reste
    prioritaire (comportement historique). Trié par position et
    re-numéroté par fonction (clés (func, index) cohérentes)."""
    if not ast_blocks:
        return blocks
    cfg_ranges = [(b["spans"][0][0], b["spans"][-1][1])
                  for b in ast_blocks
                  if b.get("src") == "cfg" and b.get("spans")]
    kept = []
    for b in blocks:
        if not b.get("spans"):
            kept.append(b)
            continue
        s, e = b["spans"][0][0], b["spans"][-1][1]
        if any(s < ce and cs < e for cs, ce in cfg_ranges):
            continue
        kept.append(b)
    ranges = [(b["spans"][0][0], b["spans"][-1][1])
              for b in kept if b.get("spans")]
    merged = list(kept)
    for ab in ast_blocks:
        s, e = ab["spans"][0]
        if any(s < re_ and rs < e for rs, re_ in ranges):
            continue
        merged.append(ab)
    merged.sort(key=lambda b: b["spans"][0][0])
    counts = {}
    for b in merged:
        c = counts.get(b["func"], 0)
        b["index"] = c
        counts[b["func"]] = c + 1
    return merged


def _intrinsic_prepass(text, timeout=30):
    """0.4.8 — pré-passe d'abaissement des intrinsèques LLVM i64
    (llvm.fshl/fshr/bswap/bitreverse/{u,s}{min,max}) en IR pur.

    L'abaissement n'est accepté que si le texte résultat re-parse
    (ll_ast.parse_module) et re-vérifie (llvm_verify) — sinon le texte
    ORIGINAL est rendu (fail-soft). Retourne (text, nb_abaissés)."""
    try:
        from ll_ast import (count_lowerable_intrinsics,
                            lower_llvm_intrinsics, parse_module)
    except Exception:
        return text, 0
    try:
        n = count_lowerable_intrinsics(text)
    except Exception:
        return text, 0
    if not n:
        return text, 0
    try:
        out = lower_llvm_intrinsics(text)
        if out == text:
            return text, 0
        parse_module(out)
    except Exception:
        return text, 0
    if llvm_verify(out, timeout=timeout) == "FAIL":
        return text, 0
    return out, n


def _ieee_prepass(text):
    """Abaisse les intrinsèques et cas IEEE prouvés, sans altérer les autres."""
    try:
        try:
            from .ieee754_lean import ieee754_pass
        except ImportError:
            from ieee754_lean import ieee754_pass
        out, report = ieee754_pass(text)
        if out == text:
            return text, 0, report.get("status", "SKIPPED")
        try:
            from .ll_ast import parse_module
        except ImportError:
            from ll_ast import parse_module
        parse_module(out)
    except Exception:
        return text, 0, "ERROR"
    if llvm_verify(out) == "FAIL":
        return text, 0, "VERIFY_FAIL"
    return out, report.get("rewritten", 0), report.get("status", "OK")


def mem2reg_prepass(text, timeout=30):
    """0.4.6 — pré-passe `opt -passes=mem2reg` OPTIONNELLE et FAIL-SOFT.

    Active par AEGIS_MEM2REG=1 ; ne s'exécute que si `opt` est présent.
    La sortie est acceptée SEULEMENT si elle re-parse (ll_ast.parse_module)
    et re-vérifie (llvm_verify) — sinon le texte ORIGINAL est rendu.
    Retourne (text, status) avec status ∈ {"off", "no_opt", "ok", "fail"}."""
    if os.environ.get("AEGIS_MEM2REG", "0") != "1":
        return text, "off"
    opt = shutil.which("opt")
    if not opt:
        return text, "no_opt"
    try:
        r = subprocess.run([opt, "-passes=mem2reg", "-S", "-o", "-"],
                           input=text.encode("utf-8"), capture_output=True,
                           timeout=timeout)
        if r.returncode != 0 or not r.stdout:
            return text, "fail"
        out = r.stdout.decode("utf-8", "replace")
        from ll_ast import parse_module
        parse_module(out)
    except Exception:
        return text, "fail"
    if llvm_verify(out, timeout=timeout) == "FAIL":
        return text, "fail"
    return out, "ok"


def _count_overflow_flags(block, text):
    """0.4.6 — compte les instructions à drapeaux nuw/nsw/exact/disjoint
    dans le SPAN du bloc (lecture source, fail-soft : sans span, 0)."""
    spans = block.get("spans")
    if not spans:
        return 0
    s = spans[0][0]
    e = spans[-1][1]
    span = text[s:e]
    return len(_FLAG_RE.findall(span))


_FLAG_RE = re.compile(
    r"\b(?:add|sub|mul|shl|lshr|ashr|udiv|sdiv|or)\s+"
    r"(?=[^,\n]*\b(?:nuw|nsw|exact|disjoint)\b)")


def optimize_module(text, optimize_fn=None, max_cost=6, smt_instrs=6,
                    width=64, verbose=True, hot_only=False):
    """Passe complète : scan → optimisation par bloc → réécriture in-place.

    optimize_fn : injectable (tests) ; défaut = pipeline.optimize (lean
    inline — seuls les blocs PROVED sont réécrits). Le découpage combine
    le scanner regex historique et le parseur AST (ll_ast) : les blocs AST
    supplémentaires (blocs que les regex ratent) s'ajoutent sans jamais
    remplacer un bloc scanner. 0.4.6 : pré-passe mem2reg optionnelle
    (AEGIS_MEM2REG=1, fail-soft), décompte des drapeaux nuw/nsw par bloc
    (politique fail-closed : un bloc à drapeaux n'est réécrit que sous
    preuve INCONDITIONNELLE — jamais avec une hypothèse non déchargée) et
    décompte des îlots purs (island outlining chirurgical). Retourne
    (module_text_final, report) ; en cas d'échec de `opt -passes=verify`,
    le module ORIGINAL est rendu avec report["verify"]="FAIL" (fail-closed).
    """
    from frontend import scan_ll_blocks
    from slicer import rewrite_ll_blocks
    if optimize_fn is None:
        from pipeline import optimize as optimize_fn
    text, m2r = mem2reg_prepass(text)
    text, n_intr = _intrinsic_prepass(text)
    text, n_ieee, ieee_status = _ieee_prepass(text)
    # 0.5.1 — inlining sélectif des fonctions pures du module (avant la
    # détection d'îlots purs et l'optimisation). FAIL-CLOSED : rejet de la
    # récursion directe/mutuelle par construction ; si `opt -passes=verify`
    # échoue sur le module inliné, le texte original est conservé.
    n_inlined = 0
    try:
        from ll_ast import inline_pure_callees
        inl_text, n_inlined = inline_pure_callees(text)
        if n_inlined and inl_text != text:
            if llvm_verify(inl_text) == "FAIL":
                n_inlined = 0
            else:
                text = inl_text
        else:
            n_inlined = 0
    except Exception:
        n_inlined = 0
    blocks, skipped = scan_ll_blocks(text)
    if hot_only:
        try:
            from .source_tools import filter_hot_blocks
        except ImportError:
            from source_tools import filter_hot_blocks
        blocks, skipped = filter_hot_blocks(blocks, skipped, text)
    ast_extra = 0
    n_islands = 0
    n_diamonds = 0
    n_unrolled = 0
    try:
        from ll_ast import (ast_scan_blocks, count_cfg_opportunities,
                            parse_module, pure_islands)
        ast_blocks = ast_scan_blocks(text)
        try:
            n_islands = sum(len(pure_islands(f)) for f in
                            parse_module(text).functions)
        except Exception:
            n_islands = 0
        try:
            n_diamonds, n_unrolled = count_cfg_opportunities(text)
        except Exception:
            n_diamonds, n_unrolled = 0, 0
    except Exception:
        ast_blocks = []
    if ast_blocks:
        blocks = _merge_blocks(blocks, ast_blocks)
        ast_extra = sum(1 for b in blocks if b.get("src") == "ast")
    omap = {}
    rows = []
    n_flags_blocks = 0
    for b in blocks:
        name = f"aegis_{_sanitize_func_name(b['func'])}_{b['index']}"
        n_flags = _count_overflow_flags(b, text)
        if n_flags:
            n_flags_blocks += 1
        try:
            res = optimize_fn(b["prog"], b["consts"], b["n_inputs"],
                              name=name, max_cost=max_cost,
                              smt_instrs=smt_instrs, width=width,
                              use_cache=False, lean="inline")
        except Exception as exc:
            if verbose:
                print(f"  ✗ {b['func']}#{b['index']} : "
                      f"erreur étage ({type(exc).__name__})")
            res = {"status": "FAILED"}
        status = res.get("status")
        rows.append({"func": b["func"], "index": b["index"],
                     "status": status,
                     "cost": res.get("cost"), "spec_cost": res.get("spec_cost"),
                     "stage": res.get("stage"), "flags": n_flags})
        # FAIL-CLOSED : un bloc portant des drapeaux nuw/nsw n'est réécrit
        # que si la preuve est INCONDITIONNELLE (aucune hypothèse).
        if status == "PROVED" and res.get("prog") is not None \
                and not res.get("hypotheses"):
            omap[(b["func"], b["index"])] = {
                "prog": res["prog"], "consts": res["consts"],
                "n_inputs": b["n_inputs"]}
    new_text, rewritten = (rewrite_ll_blocks(text, omap, blocks=blocks)
                           if omap else (text, []))
    verify = llvm_verify(new_text)
    if verify == "FAIL":
        return text, {"blocks": len(blocks), "proved": len(omap),
                      "ast_extra": ast_extra, "rewritten": [],
                      "skipped": skipped, "rows": rows, "verify": "FAIL",
                      "islands": n_islands, "flags_blocks": n_flags_blocks,
                      "mem2reg": m2r, "intrinsics": n_intr,
                      "ieee": n_ieee, "ieee_cert": ieee_status,
                      "inlined": n_inlined,
                      "diamonds": n_diamonds, "unrolled": n_unrolled,
                      "loops": {"linear_acc": 0, "kernighan": 0,
                                "rejected": 0}}
    mem = {"forward": 0, "redundant": 0, "cert": "SKIPPED",
           "bounded_unroll": 0, "bounded_cert": "SKIPPED"}
    if new_text != text:
        try:
            from mem_sym import memory_pass
            mem_text, mem = memory_pass(new_text, verbose=verbose)
            mem_verify = llvm_verify(mem_text)
            if mem_verify == "FAIL":
                mem = {"forward": 0, "redundant": 0, "cert": "VERIFY_FAIL"}
            else:
                new_text = mem_text
        except Exception:
            mem = {"forward": 0, "redundant": 0, "cert": "ERROR"}
    # 0.5.1 — réduction des boucles symboliques (idiomes fermés O(1) :
    # accumulation linéaire, Kernighan SWAR). FAIL-CLOSED : la réécriture
    # n'est conservée que si son certificat Lean passe ET que
    # `opt -passes=verify` accepte le module réécrit.
    loops = {"linear_acc": 0, "kernighan": 0, "rejected": 0}
    try:
        from ll_ast import loop_idiom_pass
        loop_text, loops = loop_idiom_pass(new_text, certify=True,
                                           verbose=verbose)
        if loops.get("linear_acc", 0) + loops.get("kernighan", 0) \
                and loop_text != new_text:
            if llvm_verify(loop_text) == "FAIL":
                loops = {"linear_acc": 0, "kernighan": 0, "rejected": 0}
            else:
                new_text = loop_text
    except Exception:
        loops = {"linear_acc": 0, "kernighan": 0, "rejected": 0}
    if verbose:
        print(f"  ▶ {len(blocks)} bloc(s) pur(s) ({ast_extra} via AST), "
              f"{len(skipped)} ignoré(s), {len(omap)} prouvé(s), "
              f"{len(rewritten)} réécrit(s), verify={verify}, "
              f"mémoire=fwd:{mem['forward']} rld:{mem['redundant']} "
              f"sroa:{mem.get('sroa', 0)} ({mem['cert']}), îlots={n_islands}, "
              f"drapeaux={n_flags_blocks}, mem2reg={m2r}, "
              f"inlinés={n_inlined}, intrinsèques={n_intr}, "
              f"ieee={n_ieee}({ieee_status}), "
              f"losanges={n_diamonds}, déroulés={n_unrolled}, "
              f"boucles=lin:{loops['linear_acc']} ker:{loops['kernighan']}")
    return new_text, {"blocks": len(blocks), "proved": len(omap),
                      "ast_extra": ast_extra, "rewritten": rewritten,
                      "skipped": skipped, "rows": rows, "verify": verify,
                      "memory": mem,
                      "islands": n_islands, "flags_blocks": n_flags_blocks,
                      "mem2reg": m2r, "intrinsics": n_intr,
                      "ieee": n_ieee, "ieee_cert": ieee_status,
                      "inlined": n_inlined,
                      "diamonds": n_diamonds, "unrolled": n_unrolled,
                      "loops": loops}


def run_file(path, out=None, max_cost=6, smt_instrs=6, width=64,
             verbose=True, hot_only=False, uarch_xml=None):
    """Lit un module, applique la passe, écrit le résultat (atomique)."""
    if uarch_xml:
        try:
            try:
                from .uarch_twin import load_uops_info
            except ImportError:
                from uarch_twin import load_uops_info
            load_uops_info(uarch_xml)
        except Exception:
            return None, {"verify": "UNAVAILABLE",
                          "uarch_xml": "UNAVAILABLE"}
    with open(path, "r", encoding="utf-8") as f:
        text = f.read()
    new_text, report = optimize_module(text, max_cost=max_cost,
                                       smt_instrs=smt_instrs, width=width,
                                       verbose=verbose, hot_only=hot_only)
    out = out or (path[:-3] + ".aegis.ll" if path.endswith(".ll")
                  else path + ".aegis.ll")
    if report["verify"] == "FAIL":
        return None, report
    d = os.path.dirname(os.path.abspath(out)) or "."
    os.makedirs(d, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=".aegis_opt_", dir=d)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(new_text)
        os.replace(tmp, out)
    except BaseException:
        if os.path.exists(tmp):
            os.remove(tmp)
        raise
    report["out"] = out
    return out, report


def main(argv=None):
    ap = argparse.ArgumentParser(
        prog="opt-aegis",
        description=("opt-aegis — passe Aegis-bv sur un module LLVM IR "
                     "complet : DAGs purs optimisés et réécrits in-place "
                     "après preuve Lean 4, vérification opt -passes=verify."))
    ap.add_argument("module", help="fichier .ll (module LLVM IR complet)")
    ap.add_argument("--out", default=None, metavar="CHEMIN",
                    help="module réécrit (défaut : <module>.aegis.ll)")
    ap.add_argument("--max-cost", type=int, default=6)
    ap.add_argument("--smt-instrs", type=int, default=6)
    ap.add_argument("--width", type=int, default=64, choices=(8, 16, 32, 64))
    ap.add_argument("--hot-only", action="store_true")
    ap.add_argument("--uarch-xml", default=None, metavar="CHEMIN",
                    help="mesures uops.info XML pour le classement uarch")
    args = ap.parse_args(argv)
    out, report = run_file(args.module, out=args.out,
                           max_cost=args.max_cost,
                           smt_instrs=args.smt_instrs, width=args.width,
                           hot_only=args.hot_only, uarch_xml=args.uarch_xml)
    if out is None:
        if report.get("uarch_xml") == "UNAVAILABLE":
            print("✗ opt-aegis : uarch.xml UNAVAILABLE")
            return 2
        print(f"✗ opt-aegis : vérification SSA échouée "
              f"(opt -passes=verify) — module original conservé")
        return 2
    print(f"✓ opt-aegis : {out} — {report['proved']}/{report['blocks']} "
          f"bloc(s) prouvé(s), verify={report['verify']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
