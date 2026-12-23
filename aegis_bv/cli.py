"""Aegis-bv — Point d'entrée universel (aegis-bv).

Auto-injection PATH (~/.elan/bin, ~/.cargo/bin) au démarrage : évite NO_LEAN
sur Colab / terminal neuf. Codes retour 0/2/3/4 inchangés. Scan par bloc.
"""

import argparse
import json
import os
import re
import sys
import time

# ── Chantier 4.1 : auto-injection du PATH Rust & Lean ──
_HOME = os.path.expanduser("~")
for _d in (os.path.join(_HOME, ".elan", "bin"), os.path.join(_HOME, ".cargo", "bin")):
    if os.path.isdir(_d) and _d not in os.environ.get("PATH", ""):
        os.environ["PATH"] = _d + os.pathsep + os.environ.get("PATH", "")

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from i18n import tr  # noqa: E402
from ir import MASK, mask_for, prog_cost, prog_to_lean  # noqa: E402
from lean_judge import build_suite, run_lean, certify_batch, \
    _is_solver_exhaustion  # noqa: E402
from pipeline import optimize  # noqa: E402
from resources import (resolve_resource_plan,  # noqa: E402
                       apply_resource_plan)


def _fmt_nodes(n):
    if n % 1_000_000_000 == 0 and n:
        return f"{n // 1_000_000_000}G"
    if n % 1_000_000 == 0 and n:
        return f"{n // 1_000_000}M"
    return str(n)


def _auto_name(spec_prog):
    ops = "+".join(p[0] for p in spec_prog[:3])
    return "aegis_" + "".join(ch for ch in ops if ch.isalpha())[:16]


def _toolchain_fingerprint():
    try:
        try:
            from toolchain import fingerprint
        except ImportError:
            from aegis_bv.toolchain import fingerprint
        return fingerprint()
    except Exception:
        return {"available": False}


def _with_toolchain(payload):
    if not isinstance(payload, dict):
        return payload
    payload = dict(payload)
    payload["toolchain"] = _toolchain_fingerprint()
    return payload


def _dump_json(path, payload, *, indent=2, ensure_ascii=True):
    with open(path, "w", encoding="utf-8") as f:
        json.dump(_with_toolchain(payload), f, indent=indent,
                  ensure_ascii=ensure_ascii, default=str)


_PROVED_STATUSES = frozenset(("PROVED", "CACHED", "CACHED_EXHAUSTIVE"))
_CANDIDATE_STATUSES = _PROVED_STATUSES | frozenset(("CANDIDATE",))
_ANY_STATUSES = _CANDIDATE_STATUSES | frozenset(("FAILED", "BUDGET_EXHAUSTED"))


def _require_exit(args, res, code, lean_status=None, artifact_written=False):
    requirement = getattr(args, "require", None)
    if requirement is None or code == 0:
        return code
    res = res or {}
    status = "PROVED" if artifact_written or lean_status == "OK" else res.get("status")
    if requirement == "proved":
        return code
    if requirement == "candidate":
        if status in _CANDIDATE_STATUSES and res.get("prog") is not None:
            return 0
    elif requirement == "any" and status in _ANY_STATUSES:
        return 0
    return code


def _scan_require_exit(args, report, code):
    requirement = getattr(args, "require", None)
    if requirement is None:
        return code
    if requirement == "any":
        return 0 if code in (0, 2, 4) else code
    statuses = [b.get("status") for b in (report.get("blocks") or [])]
    if requirement == "candidate":
        if any(status in _CANDIDATE_STATUSES for status in statuses):
            return 0
        return code if code else 2
    proved = (code == 0 and report.get("artifact_written")
              and report.get("lean_status") == "OK")
    return 0 if proved else (code if code else 2)


def _write_json(args, name, spec_cost, res, lean_status, artifact_written, artifact=None):
    if not args.json:
        return
    payload = {"name": name, "spec_cost": spec_cost,
               "result": {k: v for k, v in res.items() if k != "lean"},
               "lean_status": lean_status, "artifact_written": artifact_written}
    if artifact is not None:
        payload["artifact"] = artifact
    _dump_json(args.json, payload)


def _report_json(report, args):
    if args.json:
        _dump_json(args.json, report)
    else:
        print(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True,
                         default=str))


def _run_audit(args):
    from source_tools import audit_files
    report = audit_files(args.audit_rewrite[0], args.audit_rewrite[1])
    _report_json(report, args)
    return {"PROVED": 0, "SMT_VERIFIED": 0, "CEX": 1}.get(report.get("status"), 2)


def _run_watch(args):
    try:
        from .watch import watch
    except ImportError:
        from watch import watch
    try:
        result = watch(args.watch, hot_only=args.hot_only,
                       once=getattr(args, "watch_once", False))
    except KeyboardInterrupt:
        return 0
    except (OSError, ValueError) as exc:
        print(f"aegis-watch: {exc}")
        return 2
    return 0 if result is None or all(code == 0 for code in result) else 2


def _run_compiler_export(args):
    from rulepack import (export_instcombine, export_isle,
                          load_proved_rules)
    rules = load_proved_rules()
    directory = args.export_rules or "aegis_compiler_rules"
    os.makedirs(directory, exist_ok=True)
    kind = args.export_compiler_rule
    if kind == "instcombine":
        filename, content = "aegis_instcombine.inc", export_instcombine(rules, None)
    else:
        filename = "aegis_rules.isle" if kind == "isle" else "aegis_rules.cranelift.isle"
        content = export_isle(rules)
    path = os.path.join(directory, filename)
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(content)
    _report_json({"status": "TEMPLATE", "format": kind,
                  "rules": len(rules), "path": path}, args)
    return 0


def _parse_demanded(text):
    if text is None:
        return None
    if text.strip().lower() == "auto":
        return "auto"
    return int(text, 0)


def _certify_scan_entries(entries, sources, path, timeout=900, width=64,
                          max_calls=64):
    """Preuve en lot, puis repli dichotomique et portable individuel.

    `certify_batch` est fail-closed : un returncode non nul marque TOUT le lot
    FAIL. On bisecte donc pour isoler le bloc fautif, puis on retente le
    singleton avec LeanConfig(use_slt=False, use_sshr=False) — le repli
    portable déjà éprouvé dans ci_smoke.py.

    entries : [(name, targ_lean, cand_lean, arity)]
    sources : name -> (spec_prog, spec_consts, cand_prog, cand_consts, arity)
              (nécessaire pour régénérer l'émission portable).

    Retourne (statuses, proved_entries, dt_total, used_fallback, calls).
    proved_entries ne contient QUE les théorèmes réellement prouvés, avec
    l'émission qui a réussi. Le budget `max_calls` borne le nombre
    d'invocations Lean ; au-delà, les blocs non résolus restent FAIL
    (honnête, jamais converti en succès).
    """
    from ir import LeanConfig

    proved = {}
    statuses = {}
    state = {"dt": 0.0, "fallback": False, "calls": 0}

    def resolve(group):
        if not group:
            return
        if state["calls"] >= max_calls:
            for e in group:
                statuses.setdefault(
                    e[0], ("FAIL", tr("cli.scan_fallback_budget")))
            return
        state["calls"] += 1
        batch, _code, dt = certify_batch(group, path, timeout=timeout,
                                         width=width)
        state["dt"] += dt
        bad = []
        for e in group:
            st, info, _d = batch.get(e[0], ("FAIL", tr("cli.scan_batch_missing"), 0.0))
            if st == "OK":
                proved[e[0]] = e
                statuses[e[0]] = ("OK", info)
            else:
                bad.append((e, st, info))
        if not bad:
            return
        if len(group) > 1:
            state["fallback"] = True
            mid = len(group) // 2
            resolve(group[:mid])
            resolve(group[mid:])
            return
        entry, st, info = bad[0]
        name, _t, _c, arity = entry
        src = sources.get(name)
        if src is None or state["calls"] >= max_calls:
            statuses[name] = (st, info)
            return
        state["fallback"] = True
        spec_prog, spec_consts, cand_prog, cand_consts, _n = src
        cfg = LeanConfig(use_slt=False, use_sshr=False)
        e2 = (name,
              prog_to_lean(spec_prog, spec_consts, arity, cfg, width),
              prog_to_lean(cand_prog, cand_consts, arity, cfg, width),
              arity)
        state["calls"] += 1
        b2, _c2, dt2 = certify_batch([e2], path, timeout=timeout, width=width)
        state["dt"] += dt2
        st2, info2, _d2 = b2.get(name, ("FAIL", tr("cli.scan_fallback_missing"), 0.0))
        if st2 == "OK":
            proved[name] = e2
            statuses[name] = ("OK", tr("cli.scan_fallback_ok"))
        else:
            statuses[name] = (st2, info2)

    resolve(list(entries))
    final = [proved[e[0]] for e in entries if e[0] in proved]
    return statuses, final, state["dt"], state["fallback"], state["calls"]


_KERNEL_MARKS = ("kernel", "deep recursion", "error", "fatal")
_AXIOM_MARKS = ("axiom", "propext", "classical.choice", "quot.sound",
                "sorryax", "ofreducebool", "trustcompiler")
_VERDICT_MARKS = ("proved", "counterexample", "cex")


def _format_lean_info(info, limit=400):
    """P0.4 : sortie Lean séparée en trois blocs lisibles [kernel] /
    [axioms] / [verdict] (le reste sous [lean]).

    Pourquoi : en cas d'échec, stdout+stderr Lean arrivaient mélangés —
    le fail-closed fonctionnait (aucun axiome hors allowlist accepté)
    mais l'affichage rendait le diagnostic difficile. Classification par
    ligne, déterministe, sans interprétation du contenu."""
    text = str(info or "")
    if not text.strip():
        return ""
    blocks = {"[kernel]": [], "[axioms]": [], "[verdict]": [], "[lean]": []}
    for raw in text.splitlines():
        ln = raw.strip()
        if not ln:
            continue
        low = ln.lower()
        if any(m in low for m in _AXIOM_MARKS):
            blocks["[axioms]"].append(ln)
        elif any(m in low for m in _KERNEL_MARKS):
            blocks["[kernel]"].append(ln)
        elif any(m in low for m in _VERDICT_MARKS):
            blocks["[verdict]"].append(ln)
        else:
            blocks["[lean]"].append(ln)
    out = []
    for key in ("[kernel]", "[axioms]", "[verdict]", "[lean]"):
        if blocks[key]:
            out.append(key)
            out.extend("  " + l for l in blocks[key])
    return "\n".join(out)[:limit]


def _load_uarch_xml(path):
    if not path:
        return True
    try:
        try:
            from .uarch_twin import load_uops_info
        except ImportError:
            from uarch_twin import load_uops_info
        load_uops_info(path)
        return True
    except Exception:
        print("uarch.xml: UNAVAILABLE (chemin absent ou XML invalide)")
        return False


def _run_llvm_pass(args):
    """0.4.4 — passe module complet (opt-aegis) : scan multi-fonctions,
    optimisation des DAGs purs, réécriture in-place après preuve Lean 4,
    vérification `opt -passes=verify` (fail-soft si LLVM absent)."""
    from opt_aegis import run_file
    try:
        out, report = run_file(args.llvm_pass, out=args.rewrite_ir,
                               max_cost=args.max_cost,
                               smt_instrs=args.smt_instrs,
                               width=args.width,
                               hot_only=getattr(args, "hot_only", False),
                               uarch_xml=getattr(args, "uarch_xml", None))
    except Exception as e:
        print(tr("cli.llvm_pass_error", e=e))
        return 2
    if out is None:
        if report.get("uarch_xml") == "UNAVAILABLE":
            print("uarch.xml: UNAVAILABLE (chemin absent ou XML invalide)")
        else:
            print(tr("cli.llvm_pass_verify_fail"))
        return 2
    print(tr("cli.llvm_pass_done", out=out, proved=report["proved"],
             blocks=report["blocks"], verify=report["verify"]))
    return 0


def _run_scan(args):
    from frontend import scan_file
    import cache as cache_mod
    t0 = time.time()
    # V24.1 : vectorisation mémoire PRÉALABLE — appliquée à TOUT le fichier
    # .ll (y compris les fonctions `define void` que le scan scalaire i64
    # ignore), AVANT le scan scalaire. Fail-closed : sans groupe certifié,
    # le fichier reste strictement inchangé.
    vec_fused = []
    if getattr(args, "vectorize_mem", False) and getattr(args, "rewrite_ir", None):
        try:
            from mem_vec import vectorize_file
            # V24.1.1 : quand --rewrite-ir désigne un AUTRE chemin que
            # --scan-file, le fichier source n'est JAMAIS modifié : on
            # copie d'abord scan_file → rewrite_ir, puis on vectorise la
            # copie. Chemins identiques : vectorisation in-place comme
            # avant (écriture atomique de mem_vec).
            target = args.rewrite_ir
            if os.path.abspath(target) != os.path.abspath(args.scan_file):
                tdir = os.path.dirname(os.path.abspath(target))
                os.makedirs(tdir, exist_ok=True)
                import tempfile
                cfd, ctmp = tempfile.mkstemp(prefix="aegis_vec_",
                                             dir=tdir)
                try:
                    with open(args.scan_file, "r", encoding="utf-8") as f:
                        src = f.read()
                    with os.fdopen(cfd, "w", encoding="utf-8") as f:
                        f.write(src)
                    os.replace(ctmp, target)
                    ctmp = None
                finally:
                    if ctmp and os.path.exists(ctmp):
                        os.unlink(ctmp)
                vec_fused, _fused2 = vectorize_file(target, certify=True,
                                                    verbose=True)
            else:
                vec_fused, _fused2 = vectorize_file(args.scan_file,
                                                    certify=True,
                                                    verbose=True)
        except (OSError, ValueError) as e:
            print(tr("cli.vectorize_error", e=e))
            vec_fused = []
        if vec_fused:
            print(tr("cli.vectorize_prescan", n=len(vec_fused)))
    plan = getattr(args, "_plan", None)
    node_budget = plan["node_budget"] if plan else 60_000_000
    plan_threads = plan["threads"] if plan else (os.cpu_count() or 1)
    out = args.out or "Certified_Project.lean"
    try:
        blocks, skipped = scan_file(args.scan_file)
        if getattr(args, "hot_only", False):
            from source_tools import filter_hot_blocks
            with open(args.scan_file, encoding="utf-8") as source_handle:
                blocks, skipped = filter_hot_blocks(
                    blocks, skipped, source_handle.read())
    except (OSError, ValueError) as e:
        print(tr("cli.scan_impossible", e=e))
        return 0 if vec_fused else 2
    print("═" * 70)
    print(tr("cli.scan_header", path=args.scan_file, n_blocks=len(blocks),
             n_skipped=len(skipped)))
    print("═" * 70)
    for s in skipped:
        print(tr("cli.scan_skipped", func=s["func"], reason=s["reason"]))
    if not blocks:
        print(tr("cli.scan_no_blocks"))
        report = {"mode": "scan-file", "blocks": [], "skipped": skipped,
                  "artifact_written": False, "lean_status": "NO_ARTIFACT"}
        if args.json:
            _dump_json(args.json, report)
        if vec_fused:
            print(tr("cli.vectorize_only_ok", n=len(vec_fused)))
            return _scan_require_exit(args, report, 0)
        return _scan_require_exit(args, report, 2)
    workers = max(1, min(4, plan_threads, len(blocks)))
    per_threads = max(1, plan_threads // workers)

    # Dédup des blocs identiques du même fichier scanné : UN seul appel
    # optimize() par empreinte (prog, consts, n_inputs, width). Chaque bloc
    # reste nommé individuellement et re-vérifié par Lean dans la suite
    # finale (fail-closed : zéro preuve sautée — seul le travail de
    # RECHERCHE est mutualisé, pas la certification).
    fp_of = {}
    uniq = {}
    for i, b in enumerate(blocks):
        fp = cache_mod.fingerprint(b["prog"], b["consts"], b["n_inputs"], 64)
        fp_of[i] = fp
        uniq.setdefault(fp, b)
    workers = max(1, min(4, plan_threads, len(uniq)))

    def work(b):
        name = "blk_" + re.sub(r"[^\w]", "_", f"{b['func']}_{b['index']}")
        return optimize(b["prog"], b["consts"], b["n_inputs"], name=name,
                        max_cost=args.max_cost, smt_instrs=args.smt_instrs,
                        node_budget=node_budget,
                        smt_time_budget=(plan["smt_budget"] if plan else 300),
                        use_cache=not args.no_cache, verbose=False, lean="defer",
                        width=64, engine_threads=per_threads,
                        seen_bits=(plan["seen_bits"] if plan else None),
                        constant_time=bool(getattr(args, "constant_time", False)),
                        use_lean_db=bool(getattr(args, "lean_db", False)))

    res_by_fp = {}
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=workers) as ex:
        for fp, res in ex.map(lambda item: (item[0], work(item[1])),
                              list(uniq.items())):
            res_by_fp[fp] = res
    rows = []
    for i, b in enumerate(blocks):
        name = "blk_" + re.sub(r"[^\w]", "_", f"{b['func']}_{b['index']}")
        res = res_by_fp[fp_of[i]]
        rows.append((b, name, res))
        print(tr("cli.scan_row", name=name, spec=prog_cost(b["prog"]),
                 status=res["status"], cost=res["cost"]))
    entries = []
    sources = {}
    for b, name, res in rows:
        if res["status"] == "CANDIDATE":
            entries.append((name, res["targ_lean"], res["cand_lean"],
                            b["n_inputs"]))
            sources[name] = (b["prog"], b["consts"], res["prog"],
                             res["consts"], b["n_inputs"])
        elif res["status"] in ("CACHED", "CACHED_EXHAUSTIVE"):
            fp = cache_mod.fingerprint(b["prog"], b["consts"], b["n_inputs"])
            entry = cache_mod._load().get(fp)
            if entry is not None:
                cprog = [tuple(p) for p in entry["prog"]]
                entries.append((name,
                                prog_to_lean(b["prog"], b["consts"], b["n_inputs"]),
                                prog_to_lean(cprog, entry["consts"], b["n_inputs"]),
                                b["n_inputs"]))
                sources[name] = (b["prog"], b["consts"], cprog,
                                 entry["consts"], b["n_inputs"])

    report = {"mode": "scan-file", "skipped": skipped, "blocks": [],
              "artifact_written": False, "lean_status": "NO_ARTIFACT"}
    for b, name, res in rows:
        sc = prog_cost(b["prog"])
        gain = (100 * (1 - res["cost"] / sc)
                if res["cost"] is not None and sc else None)
        report["blocks"].append({"name": name, "func": b["func"],
                                 "inputs": b["inputs"],
                                 "status": res["status"], "spec_cost": sc,
                                 "cost": res["cost"],
                                 "gain_pct": round(gain, 1) if gain is not None else None,
                                 "stage": res["stage"]})
    if not entries:
        print(tr("cli.scan_no_candidates"))
        if args.json:
            _dump_json(args.json, report)
        if vec_fused:
            print(tr("cli.vectorize_only_ok", n=len(vec_fused)))
            return _scan_require_exit(args, report, 0)
        return _scan_require_exit(args, report, 2)

    out_dir = os.path.dirname(os.path.abspath(out))
    import tempfile
    fd, tmp = tempfile.mkstemp(prefix="aegis_scan_", suffix=".lean", dir=out_dir)
    os.close(fd)
    try:
        statuses, proved, dt, used_fallback, calls = _certify_scan_entries(
            entries, sources, tmp,
            timeout=getattr(args, "timeout", None) or 900)
        for name, (st, info) in statuses.items():
            if st != "OK":
                print(tr("cli.scan_lean_fail", name=name, status=st,
                         info=_format_lean_info(info)))
        report["lean_calls"] = calls
        report["lean_fallback"] = used_fallback

        if not proved or len(proved) != len(entries):
            missing = [e[0] for e in entries if e[0] not in
                       {p[0] for p in proved}]
            print(tr("cli.scan_partial", dt=f"{dt:.1f}s", missing=missing))
            report["lean_status"] = "PARTIAL"
            report["unproved"] = missing
            if args.json:
                _dump_json(args.json, report)
            return _scan_require_exit(args, report, 4)

        if used_fallback:
            # Les sous-lots ont été prouvés SÉPARÉMENT : la concaténation
            # finale doit être re-vérifiée en une passe (fail-closed).
            code = build_suite([(n, t, c, a, "scan-repli")
                                for (n, t, c, a) in proved], 64)
            st, info, dt2 = run_lean(code, tmp, 1, keep=True, timeout=900)
            dt += dt2
            if st != "OK" and _is_solver_exhaustion(info):
                # V24.1.1 : épuisement du solveur SAT interne — une seule
                # relance avec la config renforcée. Jamais de statut OK
                # sans preuve bv_decide complète.
                code = build_suite([(n, t, c, a, "scan-repli-boost")
                                    for (n, t, c, a) in proved], 64,
                                   boost=True)
                st, info, dt2 = run_lean(code, tmp, 1, keep=True, timeout=900)
                dt += dt2
            if st != "OK":
                print(tr("cli.scan_recomposed_refused", status=st,
                         info=str(info)[:300]))
                report["lean_status"] = "PARTIAL"
                if args.json:
                    _dump_json(args.json, report)
                return _scan_require_exit(args, report, 4)

        os.replace(tmp, out)
        tmp = None
        report.update(artifact_written=True, lean_status="OK", artifact=out)
        how = tr("cli.scan_how_batch_fallback") if used_fallback else tr("cli.scan_how_batch")
        print(tr("cli.scan_ok", out=out, n=len(proved), how=how,
                 calls=calls, dt=f"{dt:.1f}s"))
        # V23 : réécriture IR in-place — UNIQUEMENT les blocs Lean OK
        # (fail-closed : tout bloc non prouvé reste inchangé, et toute
        # erreur d'E/S laisse le fichier source intact).
        if getattr(args, "rewrite_ir", None):
            try:
                from slicer import rewrite_ll_blocks
                proved_names = {p[0] for p in proved}
                omap = {}
                for b, name, _res in rows:
                    if name in proved_names and name in sources:
                        omap[(b["func"], b["index"])] = {
                            "prog": sources[name][2],
                            "consts": sources[name][3],
                            "n_inputs": sources[name][4]}
                with open(args.scan_file, "r", encoding="utf-8") as f:
                    src_text = f.read()
                new_text, rw = rewrite_ll_blocks(src_text, omap)
                # V24 : coalescing mémoire SLP (fail-closed, noyau certifié
                # Lean) — appliqué APRÈS la réécriture des blocs prouvés,
                # sur le texte résultant.
                fused = []
                if getattr(args, "vectorize_mem", False):
                    from mem_vec import vectorize_mem
                    new_text, fused = vectorize_mem(new_text, certify=True,
                                                    verbose=True)
                    if fused:
                        print(tr("cli.memvec_done", n=len(fused)))
                if rw or fused:
                    rdir = os.path.dirname(os.path.abspath(args.rewrite_ir))
                    os.makedirs(rdir, exist_ok=True)
                    import tempfile
                    rfd, rtmp = tempfile.mkstemp(prefix="aegis_rw_",
                                                 dir=rdir)
                    try:
                        with os.fdopen(rfd, "w", encoding="utf-8") as f:
                            f.write(new_text)
                        os.replace(rtmp, args.rewrite_ir)
                        rtmp = None
                    finally:
                        if rtmp and os.path.exists(rtmp):
                            os.unlink(rtmp)
                    print(tr("cli.rewrite_done", path=args.rewrite_ir,
                             n=len(rw) + len(fused)))
                else:
                    print(tr("cli.rewrite_none"))
            except Exception as e:
                print(tr("cli.rewrite_error", e=e))
        if args.json:
            _dump_json(args.json, report)
        return _scan_require_exit(args, report, 0)
    finally:
        if tmp and os.path.exists(tmp):
            os.remove(tmp)


def _compile_c_mode(args):
    """0.5.0 — mode « compilateur drop-in » : --compile-c input.c -o out.c
    [--emit-pcc proofs.json].

    clang -O1 -S -emit-llvm → passes textuelles (intrinsèques, pliage des
    tables de constantes) → îlots purs (scan_ll_blocks) → optimisation +
    certification Lean 4 de CHAQUE îlot (fail-closed : un îlot non prouvé
    reste inchangé) → réécriture IR in-place → émission du fichier C des
    îlots optimisés + pack Proof-Carrying Code. Retourne un code de
    sortie : 0 OK, 2 entrée invalide, 3 clang indisponible/erreur,
    4 aucun îlot prouvé."""
    import shutil
    import subprocess
    import tempfile
    src = args.compile_c
    if not os.path.isfile(src):
        print(f"--compile-c : source introuvable : {src}")
        return 2
    out_c = args.out or (os.path.splitext(src)[0] + ".aegis.c")
    clang = shutil.which("clang")
    if clang is None:
        print("--compile-c : clang introuvable (fail-soft, rien n'est émis)")
        return 3
    try:
        r = subprocess.run(
            [clang, "-O1", "-S", "-emit-llvm", "-o", "-", src],
            capture_output=True, text=True, timeout=120)
    except Exception as e:
        print(f"--compile-c : clang a échoué : {e}")
        return 3
    if r.returncode != 0:
        print("--compile-c : clang erreur — "
              + (r.stderr or "").strip()[:300])
        return 3
    ll = r.stdout
    from ll_ast import lower_llvm_intrinsics, fold_constant_luts
    try:
        ll = lower_llvm_intrinsics(ll)
    except Exception:
        pass
    try:
        try:
            from .ieee754_lean import ieee754_pass
        except ImportError:
            from ieee754_lean import ieee754_pass
        ll, _ieee_report = ieee754_pass(ll)
    except Exception:
        pass
    ll, n_lut = fold_constant_luts(ll)
    from ll_ast import inline_pure_callees, loop_idiom_pass
    try:
        ll, n_inl = inline_pure_callees(ll)
    except Exception:
        n_inl = 0
    try:
        ll, rep = loop_idiom_pass(ll, certify=True, verbose=False)
        n_loop = rep.get("linear_acc", 0) + rep.get("kernighan", 0)
    except Exception:
        n_loop = 0
    from frontend import scan_ll_blocks
    blocks, skipped = scan_ll_blocks(ll)
    if getattr(args, "hot_only", False):
        from source_tools import hot_function_names
        with open(src, encoding="utf-8") as source_handle:
            hot_names = hot_function_names(source_handle.read(), "c")
        kept = []
        for block in blocks:
            if str(block.get("func", "")).lstrip("@") in hot_names:
                kept.append(block)
            else:
                skipped.append(dict(block, reason="hot_only_filtered"))
        blocks = kept
    print(f"--compile-c : {len(blocks)} îlot(s) pur(s) "
          f"({len(skipped)} ignoré(s), {n_lut} table(s) pliée(s), "
          f"{n_inl} appel(s) inliné(s), {n_loop} boucle(s) réduite(s))")
    if not blocks:
        return 4
    from pipeline import optimize
    from lean_judge import certify_ex
    from slicer import rewrite_ll_blocks
    from emitcode import emit_c, EmitRefused
    from pcc_bundle import emit_pcc_bundle
    omap, packs, c_parts = {}, [], []
    fd, tmp = tempfile.mkstemp(prefix="aegis_cc_", suffix=".lean")
    os.close(fd)
    n_proved = 0
    try:
        for b in blocks:
            name = "cc_" + re.sub(r"[^\w]", "_",
                                  f"{b['func']}_{b['index']}")
            try:
                res = optimize(b["prog"], b["consts"], b["n_inputs"],
                               name=name, max_cost=6, use_cache=False,
                               verbose=False, lean="defer", width=64)
            except Exception as e:
                print(f"  ✗ {name} : optimisation échouée ({e})")
                continue
            if res.get("status") != "CANDIDATE":
                continue
            st, info, _dt, _mode = certify_ex(
                name, res["targ_lean"], res["cand_lean"], b["n_inputs"],
                path=tmp, width=64)
            if st != "OK":
                print(f"  ✗ {name} : Lean {st} — îlot inchangé (fail-closed)")
                continue
            n_proved += 1
            omap[(b["func"], b["index"])] = {
                "prog": res["prog"], "consts": res["consts"],
                "n_inputs": b["n_inputs"]}
            proved_res = {"status": "PROVED", "prog": res["prog"],
                          "consts": res["consts"], "hypotheses": []}
            try:
                c_parts.append(emit_c(proved_res, b["n_inputs"], name=name,
                                      width=64))
            except EmitRefused:
                pass
            if args.emit_pcc:
                try:
                    pack = emit_pcc_bundle(
                        None, name=name, status="PROVED", width=64,
                        n_inputs=b["n_inputs"],
                        spec_prog=b["prog"], spec_consts=b["consts"],
                        cand_prog=res["prog"], cand_consts=res["consts"],
                        lean_source=res["lean"],
                        proof_mode=res.get("proof_mode"),
                        cost=res.get("cost"),
                        spec_cost=res.get("spec_cost"))
                    packs.append(pack)
                except Exception as e:
                    print(f"  ✗ {name} : pack PCC refusé ({e})")
        if not n_proved:
            print("--compile-c : aucun îlot prouvé — sortie non écrite")
            return 4
        header = ("/* Émis par Aegis-bv --compile-c : îlots purs optimisés "
                  "et certifiés Lean 4.\n"
                  "   Chaque fonction est prouvée équivalente à l'îlot "
                  "d'origine du source C. */\n"
                  "#include <stdint.h>\n")
        directory = os.path.dirname(os.path.abspath(out_c)) or "."
        os.makedirs(directory, exist_ok=True)
        import tempfile as _tf
        cfd, ctmp = _tf.mkstemp(prefix=".aegis_cc_", dir=directory)
        try:
            with os.fdopen(cfd, "w", encoding="utf-8") as f:
                f.write(header + "\n".join(c_parts) + "\n")
            os.replace(ctmp, out_c)
            ctmp = None
        finally:
            if ctmp and os.path.exists(ctmp):
                os.unlink(ctmp)
        print(f"--compile-c : {n_proved} îlot(s) prouvé(s) et émis → {out_c}")
        if args.emit_pcc and packs:
            if len(packs) == 1:
                bundle = packs[0]
            else:
                bundle = {"format": "aegis-pcc-multi", "format_version": 1,
                          "packs": packs}
            pdir = os.path.dirname(os.path.abspath(args.emit_pcc)) or "."
            os.makedirs(pdir, exist_ok=True)
            with open(args.emit_pcc, "w", encoding="utf-8") as f:
                json.dump(bundle, f, ensure_ascii=False, indent=1)
            print(f"--compile-c : pack PCC ({len(packs)} théorème(s)) "
                  f"→ {args.emit_pcc}")
        return 0
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)


def _run_prove_inverse(args):
    """0.6.1 P1 — preuve d'inversibilité Lean 4.

    Soumet deux fonctions LLVM IR (encode, decode) et génère
    automatiquement le théorème `decode (encode x) = x` vérifié par
    `bv_decide`, garantissant l'absence totale de perte de données
    (lossless) pour les codecs de tokens, sérialisation, bit-packing.

    Fail-closed : si les fonctions ne sont pas des transformations
    pures SSA sur des entiers (pas de mémoire, pas d'appels), ou si
    Lean 4 / bv_decide n'est pas disponible, le théorème n'est PAS
    généré et la sortie est un refus explicite."""
    enc_path, dec_path = args.prove_inverse
    try:
        with open(enc_path, "r", encoding="utf-8") as f:
            enc_text = f.read()
        with open(dec_path, "r", encoding="utf-8") as f:
            dec_text = f.read()
    except OSError as e:
        print(f"erreur : impossible de lire les fichiers : {e}")
        return 2
    from ll_ast import parse_module
    from lean_judge import LEAN_HEADER, run_lean
    import tempfile
    try:
        enc_mod = parse_module(enc_text)
        dec_mod = parse_module(dec_text)
    except Exception as e:
        print(f"erreur : parse LLVM IR échoué : {e}")
        return 2
    if not enc_mod.functions or not dec_mod.functions:
        print("erreur : une des fonctions est vide ou non parsable")
        return 2
    enc_f = enc_mod.functions[0]
    dec_f = dec_mod.functions[0]
    # Vérifications fail-closed essentielles : même signature, une
    # entrée, largeur supportée. La composition DAG est validée par
    # _prove_inverse_lean (refus si forme non supportée).
    enc_params = [t.kind for _n, t in enc_f.params]
    dec_params = [t.kind for _n, t in dec_f.params]
    if enc_params != dec_params or enc_f.ret_type.kind != dec_f.ret_type.kind:
        print("erreur : encode et decode doivent avoir la même signature")
        return 2
    width = enc_f.ret_type.size or 64
    if width not in (8, 16, 32, 64):
        print(f"erreur : largeur {width} non supportée (8/16/32/64)")
        return 2
    if len(enc_f.params) != 1:
        print(f"erreur : exactement 1 paramètre requis (trouvé "
              f"{len(enc_f.params)}) — les codecs unaires (x → x) sont "
              f"le périmètre 0.6.1")
        return 2
    code = _prove_inverse_lean(enc_f, dec_f, width)
    if code is None:
        print("erreur : impossible de composer encode/decode en "
              "théorème Lean (multi-bloc, op non supportée, ou forme "
              "non SSA — refus fail-closed)")
        return 2
    full = LEAN_HEADER + "\n" + code
    d = os.path.join(tempfile.gettempdir(), "aegis_inverse")
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, "inverse_proof.lean")
    st, info, _dt = run_lean(full, path, 8, keep=True, timeout=180)
    if st == "OK":
        print(f"✅ Preuve d'inversibilité Lean 4 : decode(encode(x)) = x "
              f"PROUVÉ (bv_decide, {width} bits)")
        print(f"   Fichier : {path}")
        return 0
    print(f"❌ Preuve NON établie (statut {st}) — voir {path}")
    if info:
        print(info[:500])
    return 1


def _prove_inverse_lean(enc_f, dec_f, width):
    """Compose encode/decode en un théorème Lean 4 bit-à-bit.

    Périmètre 0.6.1 : les deux fonctions doivent être mono-blocs SSA
    purs (ops arithmétiques/logiques/shifts sur BitVec). Chaque fonction
    est convertie en expression Lean, puis composée :
    `decode (encode x) = x`. Retourne le code Lean ou None si les
    formes ne sont pas supportées (fail-closed)."""
    SYM = {"add": "+", "sub": "-", "mul": "*", "and": "&&&",
           "or": "|||", "xor": "^^^"}
    SHIFT = {"shl": "<<<", "lshr": ">>>", "ashr": ">>>"}

    def func_to_lean(f, input_expr, prefix):
        """Convertit une fonction mono-bloc SSA en (lignes Lean, expr).

        input_expr : expression Lean de l'unique paramètre.
        Retourne (lignes, expression_de_retour) ou (None, None)."""
        # Blocs non vides (le parseur ouvre un bloc `entry` fantôme)
        blocks = [b for b in f.blocks if b.insts]
        if len(blocks) != 1 or len(f.params) != 1:
            return None, None
        b = blocks[0]
        env = {f.params[0][0]: input_expr}  # nom SSA → expr Lean
        lines = []
        counter = [0]

        def fresh():
            counter[0] += 1
            return f"{prefix}{counter[0]}"

        def operand_expr(tok):
            tok = tok.strip()
            # Retirer un éventuel préfixe de type (ex. "i64 %r")
            m = re.match(r"^i\d+\s+(.*)$", tok)
            if m:
                tok = m.group(1).strip()
            if tok.startswith("%"):
                name = tok[1:]
                if name in env:
                    return env[name]
                return None
            try:
                return f"({int(tok)} : BitVec {width})"
            except ValueError:
                return None

        for inst in b.insts:
            if inst.op == "ret":
                ops = inst.ops if isinstance(inst.ops, list) else [inst.ops]
                if not ops:
                    return None, None
                ret_expr = operand_expr(ops[0])
                if ret_expr is None:
                    return None, None
                return lines, ret_expr
            if inst.op not in SYM and inst.op not in SHIFT:
                return None, None  # op non supportée (fail-closed)
            if inst.dst is None:
                return None, None
            ops = inst.ops if isinstance(inst.ops, list) else [inst.ops]
            if len(ops) < 2:
                return None, None
            a = operand_expr(ops[0])
            bop = operand_expr(ops[1])
            if a is None or bop is None:
                return None, None
            tmp = fresh()
            if inst.op in SYM:
                lines.append(f"let {tmp} : BitVec {width} := "
                             f"({a} {SYM[inst.op]} {bop})")
            else:  # shift : le 2e opérande doit être une constante
                if ops[1].strip().startswith("%"):
                    return None, None
                m_amt = re.match(r"^(?:i\d+\s+)?(-?\d+)$", ops[1].strip())
                if not m_amt:
                    return None, None
                amt = int(m_amt.group(1))
                lines.append(f"let {tmp} : BitVec {width} := "
                             f"({a} {SHIFT[inst.op]} ({amt} : Nat))")
            env[inst.dst] = tmp
        return None, None  # pas de ret trouvé

    enc_lines, enc_expr = func_to_lean(enc_f, "x", "e")
    if enc_lines is None:
        return None
    dec_lines, dec_expr = func_to_lean(dec_f, enc_expr, "d")
    if dec_lines is None:
        return None
    all_lines = enc_lines + dec_lines
    body = "\n".join("  " + ln for ln in all_lines)
    return f"""theorem inverse_lossless (x : BitVec {width}) :
    {dec_expr} = x := by
{body}
  bv_decide

#print axioms inverse_lossless
"""


def main(argv=None):
    try:
        from ._version import __version__ as _ver
    except ImportError:
        from _version import __version__ as _ver
    ap = argparse.ArgumentParser(
        description="Aegis-bv — Superoptimiseur BitVec certifié Lean 4",
        epilog="exemples :\n"
               "  aegis-bv --expr 'x*45+y*73' --arity 2\n"
               "  aegis-bv --scan-file fichier.ll --rewrite-ir out.ll "
               "--vectorize-mem\n"
               "  aegis-bv --spec 'udiv:0,3' --consts 0,1,3\n"
               "  aegis-bv --version",
        formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--version", action="version",
                    version=f"Aegis-bv {_ver}",
                    help="affiche la version et sort")
    src = ap.add_mutually_exclusive_group(required=False)
    src.add_argument("--expr"); src.add_argument("--spec"); src.add_argument("--wat")
    src.add_argument("--ll"); src.add_argument("--scan-file")
    src.add_argument("--compile-c", default=None, metavar="INPUT.C",
                     help=("0.5.0 : mode « compilateur drop-in » — "
                           "clang -O1 -S -emit-llvm → îlots purs "
                           "(tables constantes, diamants, boucles) → "
                           "optimisation + certification Lean 4 de chaque "
                           "îlot → fichier C optimisé (-o) + pack PCC "
                           "(--emit-pcc). Fail-closed : un îlot non prouvé "
                           "reste inchangé."))
    src.add_argument("--llvm-pass", default=None, metavar="FICHIER",
                     help=("0.4.6 : passe module LLVM IR complet "
                           "(multi-fonctions) — DAGs purs optimisés et "
                           "réécrits in-place après preuve Lean 4, "
                           "vérification opt -passes=verify (fail-soft)."))
    ap.add_argument("--arity", type=int, default=1, choices=(1, 2))
    ap.add_argument("--consts", default="0,1")
    ap.add_argument("--max-cost", type=int, default=6)
    ap.add_argument("--smt-instrs", type=int, default=6)
    ap.add_argument("--width", type=int, default=64,
                    choices=(8, 16, 32, 64, 128, 256, 512))
    ap.add_argument("--free-consts", type=int, default=0)
    ap.add_argument("--demanded", default=None)
    ap.add_argument("--engine-threads", type=int, default=None)
    ap.add_argument("--sketch", action="store_true",
                    help="B3 : verrouiller le candidat e-graph comme esquisse SMT")
    ap.add_argument("--fast", action="store_true",
                    help="opt-in : sauter la passe Rust/Bitwuzla dès qu'un "
                         "gain strict est trouvé à l'étage 0 (preuve "
                         "inchangée). Le DÉFAUT est le mode Anytime borné : "
                         "cascade Algébrique → borne inférieure → Rust "
                         "(2s, AEGIS_ANYTIME_BUDGET) → Lean 4")
    ap.add_argument("--exhaustive", action="store_true",
                    help="recherche complète SANS limite de temps (Rust ∥ "
                         "Bitwuzla, budget Anytime illimité ; exclusif de "
                         "--fast)")
    ap.add_argument("--constant-time", action="store_true",
                     help="refuser divisions/remainders et candidats à latence variable")
    ap.add_argument("--emit-simd-c", default=None, metavar="CHEMIN")
    ap.add_argument("--emit-simd-rust", default=None, metavar="CHEMIN")
    ap.add_argument("--rewrite-ir", default=None, metavar="CHEMIN",
                    help="(avec --scan-file, .ll) réécrit in-place les blocs "
                         "prouvés OK par Lean ; fail-closed sinon")
    ap.add_argument("--prove-optimal", action="store_true",
                    help="V21.3 : optimalité SCOPÉE (jamais absolue)")
    ap.add_argument("--export-rules", default=None, metavar="DIR")
    ap.add_argument("--ll-flags", action="store_true",
                    help="V21.3 : nsw/nuw/exact + diamants (preuve CONDITIONNELLE)")
    ap.add_argument("--no-race", action="store_true",
                    help="A7 : désactiver la course Rust ∥ Bitwuzla")
    ap.add_argument("--vectorize-mem", action="store_true",
                    help="V24 : (avec --scan-file, .ll) coalescing SLP "
                         "scalaire → <4 x i32> (add/sub/xor contigus, "
                         "alignement prouvé, noyau certifié Lean 4 ; "
                         "fail-closed : refus si le moindre critère "
                         "d'aliasing/alignement n'est pas prouvable)")
    ap.add_argument("--extract-loop-bodies", action="store_true",
                    help="0.6.1 P1 : au lieu de rejeter toute fonction "
                         "contenant une boucle à borne dynamique "
                         "(back-edge), isoler et optimiser in-place "
                         "uniquement le segment de calcul pur à "
                         "l'intérieur d'une itération, en conservant "
                         "le contrôle de flux de la boucle intact")
    ap.add_argument("--prove-inverse", nargs=2, default=None,
                    metavar=("ENCODE", "DECODE"),
                    help="0.6.1 P1 : soumettre deux fonctions LLVM IR "
                         "(encode, decode) et générer automatiquement "
                         "le théorème decode(encode(x)) = x vérifié "
                         "par bv_decide dans Lean 4 (garantit lossless)")
    ap.add_argument("--mca-cpu", default=None, metavar="CPU",
                    help="V24 : classement des candidats par coût matériel "
                         "réel via llvm-mca -mcpu=CPU (ex. x86-64, native ; "
                         "fail-soft : repli sur le coût abstrait si llvm-mca "
                         "est absent)")
    ap.add_argument("--bench-vs-llvm", action="store_true",
                    help="V25 : mesure llvm-mca (cycles CPU, débit "
                         "Block RThroughput) du programme AVANT et APRÈS "
                         "optimisation et affiche le gain matériel exact "
                         "(fail-soft : silencieux si llvm-mca est absent)")
    ap.add_argument("--prove-all-widths", action="store_true",
                    help="V24 : (scalaire) après une preuve OK, prouve la "
                         "règle sur les largeurs 8/16/32/64 et n'enregistre "
                         "dans learned_rules.json que les largeurs réellement "
                         "prouvées OK par Lean 4 (fail-closed)")
    ap.add_argument("--mine-rules", type=int, default=0, metavar="N",
                    help="0.4.1 : mineur hors-ligne « Ruler/babble » — "
                         "examine N specs engendrées, extrait les identités "
                         "minimales non redondantes via l'e-graph puis quitte "
                         "(hors-ligne, aucun oracle externe ; les règles "
                         "restent UNPROVED sauf preuve Lean 4 réelle avec "
                         "--mine-rules-prove)")
    ap.add_argument("--mine-rules-out", default="aegis_rulepack.json",
                    metavar="CHEMIN",
                    help="0.4.1 : chemin du pack JSON écrit par --mine-rules "
                         "(défaut : aegis_rulepack.json ; un pack existant "
                         "est rechargé pour un mining incrémental)")
    ap.add_argument("--mine-rules-prove", action="store_true",
                    help="0.4.1 : avec --mine-rules, relance le pipeline "
                         "COMPLET (diff_check + Bitwuzla + Lean 4) sur chaque "
                         "candidate retenue ; seules les preuves réellement "
                         "OK passent à LEAN_OK (fail-closed)")
    ap.add_argument("--profile", default="balanced",
                    choices=("eco", "balanced", "max", "extreme"),
                    help="V24.1 : profil de puissance — eco (2 threads, "
                         "RAM ≤ 256 Mo), balanced (défaut), max (500M nœuds), "
                         "extreme (2G nœuds + accélérateurs opt-in). Ne "
                         "change JAMAIS la force des oracles")
    ap.add_argument("--max-ram-mb", type=int, default=None, metavar="MO",
                    help="V24.1 : plafond RAM personnalisé (surcharge le "
                         "profil) ; node_budget recalculé proportionnellement")
    ap.add_argument("--node-budget", type=int, default=None, metavar="N",
                    help="V24.1 : budget de nœuds du moteur Rust (surcharge "
                         "le profil)")
    ap.add_argument("--smt-budget", type=int, default=None, metavar="S",
                    help="V24.1 : budget Bitwuzla en secondes (surcharge le "
                         "profil)")
    ap.add_argument("--timeout", type=int, default=None, metavar="S",
                    help="0.5.6 : budget par appel Lean du mode --scan-file "
                         "en secondes (défaut 900)")
    ap.add_argument("--lean-db", action="store_true", default=False,
                    help="V24.1 : mine d'or formelle Lean 4 (DÉSACTIVÉ par "
                         "défaut ; opt-in) — propose des candidats à l'étage "
                         "'lean_db', ensuite intégralement re-vérifiés par "
                         "diff_check + Bitwuzla + bv_decide + #print axioms")
    ap.add_argument("--sync-lean-db", nargs="?", const="", default=None,
                    metavar="CHEMIN",
                    help="V24.1 : importe/synchronise un pack "
                         "lean_bitvec_db.json dans ~/.cache/aegis-bv/ "
                         "(ON-DEMAND uniquement) puis quitte ; défaut : "
                         "AEGIS_LEAN_DB_PATH")
    ap.add_argument("--proof-mode", default="auto",
                    choices=("auto", "nat", "split", "bv"),
                    help="P0.1 : mode de preuve du chemin nat (constdiv/"
                         "udiv) — auto : escalade nat→split→bv (défaut) ; "
                         "nat : strips omega inline ; split : strips en "
                         "théorèmes auxiliaires exportés (contourne le "
                         "rejet kernel 'deep recursion') ; bv : bv_decide "
                         "direct (peut exploser sur le produit 2w bits)")
    ap.add_argument("--keep-lean-files", action="store_true",
                    help="P2.3 : conserve les fichiers .lean générés même "
                         "en échec (diagnostic d'un rejet kernel ; équivaut "
                         "à AEGIS_KEEP_LEAN=1)")
    ap.add_argument("--strict-tcb", action="store_true",
                    help="0.2.0 : mode chaîne complète (choix documenté) — "
                         "REFUSE tout PROVED fast-path et tout PROVED sans "
                         "audit TCB (équivalent à AEGIS_STRICT_TCB=1). Seul, "
                         "il implique une recherche exhaustive ; combiné à "
                         "--fast explicite, tout PROVED fast-path est REFUSÉ "
                         "(FAILED reason=strict_fast_path_refused, sortie 2) "
                         "— relancer sans --fast. S'applique aux preuves "
                         "fraîches ET aux cache hits : une entrée de cache "
                         "produite en mode fast (ou de mode inconnu) est "
                         "refusée en strict — utiliser --fresh-cache")
    ap.add_argument("--arch", default=None,
                    choices=("x86_64_zen4", "x86_64_golden_cove",
                             "arm64_neoverse_v2", "riscv64_u74"),
                    help=tr("cli.flag_arch"))
    ap.add_argument("--uarch-xml", default=None, metavar="CHEMIN",
                    help="charge les mesures uops.info XML pour le classement "
                         "micro-architectural ; UNAVAILABLE si absent/invalide")
    ap.add_argument("--omega-brain", default=None, metavar="CHEMIN",
                    help="Aegis-bv 0.4.8 : boucle méta-cognitive sur un fichier "
                         "IR source (JSON du rapport sur stdout ; code 0 "
                         "uniquement si évidence validée, 1 non prouvé, "
                         "2 structurel)")
    ap.add_argument("--lang", default=None, choices=("en", "fr"),
                    help="langue de l'interface (en/fr) ; défaut : sélection "
                         "interactive ou fr")
    ap.add_argument("--name", default=None)
    ap.add_argument("-o", "--out", default=None,
                    help="0.5.0 : fichier de sortie (alias -o pour "
                         "--compile-c input.c -o output.c)")
    ap.add_argument("--json", default=None)
    ap.add_argument("--self-test", action="store_true",
                    help="0.6.2 : diagnostic de la chaîne d’outils, puis sortie")
    ap.add_argument("--require", choices=("proved", "candidate", "any"),
                    default=None,
                    help="0.6.2 : filtre les codes de sortie CI selon le "
                         "verdict (proved, candidate ou any)")
    ap.add_argument("--source", default=None, metavar="FICHIER",
                    help="0.6.3 : source C/Rust pure pour --emit-patch")
    ap.add_argument("--emit-patch", default=None, metavar="CHEMIN",
                    help="0.6.3 : génère un patch Git après preuve Lean")
    ap.add_argument("--suggest-assumes", action="store_true",
                    help="0.6.3 : suggère des hypothèses depuis les CEX")
    ap.add_argument("--cex", default=None, metavar="JSON",
                    help="0.6.3 : fichier de contre-exemples pour --suggest-assumes")
    ap.add_argument("--audit-rewrite", nargs=2, default=None,
                    metavar=("AVANT", "APRES"),
                    help="0.6.3 : compare deux fonctions et retourne un CEX ou un certificat")
    ap.add_argument("--hot-only", action="store_true",
                    help="0.6.3 : ne traite que les fonctions marquées hot")
    ap.add_argument("--ai-propose", action="store_true",
                    help="0.6.3 : propositions d’un modèle local opt-in, jamais prouvées implicitement")
    ap.add_argument("--ai-command", default=None,
                    help="0.6.3 : commande du modèle local (défaut : AEGIS_AI_COMMAND)")
    ap.add_argument("--smt-portfolio", action="store_true",
                    help="0.6.3 : course Kissat/CaDiCaL multi-graines avec repli Bitwuzla")
    ap.add_argument("--watch", default=None, metavar="DIR",
                    help="0.6.3 : surveille localement un dossier C/Rust/LLVM/WAT")
    ap.add_argument("--watch-once", action="store_true",
                    help="0.6.3 : avec --watch, analyse une seule passe puis quitte")
    ap.add_argument("--export-compiler-rule", nargs="?", const="isle",
                    default=None, choices=("instcombine", "isle", "cranelift"),
                    help="0.6.3 : exporte les règles prouvées en template compilateur")
    ap.add_argument("--deobfuscate-mba", action="store_true",
                    help="0.6.3 : réduit les expressions Mixed Boolean-Arithmetic")
    ap.add_argument("--energy-report", action="store_true",
                    help="0.6.3 : rapport énergétique analytique avant/après")
    ap.add_argument("--emit-edge-tests", default=None, metavar="CHEMIN",
                    help="0.6.3 : exporte des tests C/Rust depuis une preuve OK")
    ap.add_argument("--no-cache", action="store_true"); ap.add_argument("--fresh-cache", action="store_true")
    ap.add_argument("--trust-cache", action="store_true",
                    help="0.4.1 : mode confiance disque optionnelle — un "
                         "cache hit portant une signature SHA-256 valide "
                         "(cert_sha : preuve + programme + constantes + "
                         "coût) est servi SANS re-jouer Lean (< 5 ms au "
                         "lieu de ~0,9 s/bloc). Défaut : re-vérification "
                         "Lean à chaque hit ; ignoré en --strict-tcb")
    ap.add_argument("--emit-c", default=None, metavar="CHEMIN",
                    help="V20 : exporter le programme prouvé en C99 "
                         "(fail-closed : refusé si non prouvé)")
    ap.add_argument("--emit-rust", default=None, metavar="CHEMIN",
                    help="V20 : exporter le programme prouvé en Rust "
                         "(fail-closed : refusé si non prouvé)")
    ap.add_argument("--certify-ct", action="store_true",
                    help="0.4.8 : synthèse Constant-Time certifiée — force "
                         "la réécriture branchless (élimination des "
                         "select) et refuse PROVED sans certificat Lean 4 "
                         "CT (équivalence + absence structurelle de fuite)")
    ap.add_argument("--secret-inputs", default=None, metavar="I,J",
                    help="0.4.8 : indices des entrées secrètes (ex. 0 ou "
                         "0,1) — consignés dans le certificat CT et le "
                         "pack PCC")
    ap.add_argument("--emit-pcc", default=None, metavar="CHEMIN",
                    help="0.4.8 : émettre un pack Proof-Carrying Code JSON "
                         "auto-suffisant (code optimisé, IR canonique, "
                         "théorème Lean 4, empreinte SHA-256 liée)")
    ap.add_argument("--verify-pcc", default=None, metavar="CHEMIN",
                    help="0.4.8 : vérifier un pack PCC (intégrité SHA-256 "
                         "+ rejeu du juge Lean 4), puis sortir")
    args = ap.parse_args(argv)
    if not _load_uarch_xml(getattr(args, "uarch_xml", None)):
        return 2
    if args.ai_command:
        os.environ["AEGIS_AI_COMMAND"] = args.ai_command
    if args.smt_portfolio:
        os.environ["AEGIS_SMT_PORTFOLIO"] = "1"
    if args.lang:
        from i18n import set_lang as _set_lang
        _set_lang(args.lang)
    if args.keep_lean_files:
        os.environ["AEGIS_KEEP_LEAN"] = "1"
    if args.strict_tcb:
        os.environ["AEGIS_STRICT_TCB"] = "1"
    if args.proof_mode != "auto":
        os.environ["AEGIS_PROOF_MODE"] = args.proof_mode
    if args.self_test:
        try:
            from toolchain import self_test
        except ImportError:
            from aegis_bv.toolchain import self_test
        return self_test()
    if args.audit_rewrite:
        return _run_audit(args)
    if args.watch:
        return _run_watch(args)
    if args.export_compiler_rule:
        return _run_compiler_export(args)
    # 0.4.8 : --verify-pcc — vérification d'un pack Proof-Carrying Code
    # (intégrité SHA-256 + rejeu du juge Lean 4), puis sortie immédiate
    # (code 0 = vérifié, 1 = refusé — fail-closed : sans Lean local le pack
    # n'est JAMAIS déclaré vérifié).
    if args.verify_pcc:
        from pcc_bundle import verify_pcc_bundle
        rep = verify_pcc_bundle(args.verify_pcc)
        if rep["ok"]:
            print(tr("cli.verify_pcc_ok", path=args.verify_pcc,
                     name=str(rep["details"].get("name") or "?"),
                     width=str(rep["details"].get("width") or "?")))
            return 0
        print(tr("cli.verify_pcc_fail", path=args.verify_pcc,
                 codes=",".join(rep["codes"])))
        return 1
    # 0.5.0 : --compile-c — mode « compilateur drop-in » (sortie immédiate).
    if getattr(args, "compile_c", None):
        return _compile_c_mode(args)
    # 0.4.8 : --secret-inputs "0,1" → [0, 1] (validé ensuite par le
    # pipeline : un indice hors portée refuse le statut, fail-closed).
    _secret_inputs = None
    if getattr(args, "secret_inputs", None):
        try:
            _secret_inputs = [int(s) for s in
                              str(args.secret_inputs).split(",")
                              if s.strip() != ""]
        except ValueError:
            print(tr("cli.secret_invalid", v=args.secret_inputs))
            return 2
    # Ω 0.2.0a0 : orchestrateur méta-cognitif — mode dédié, sortie immédiate.
    if args.omega_brain:
        try:
            with open(args.omega_brain, "r", encoding="utf-8") as handle:
                source_ir = handle.read()
        except OSError:
            print(tr("omega_brain.error.source_unreadable"), file=sys.stderr)
            return 2
        from pipeline import run_omega_brain, omega_exit_code
        report = run_omega_brain(source_ir, args.width,
                                 max_rounds=None, max_candidates=None,
                                 max_wall_seconds=None,
                                 memory_path=None, seed=0)
        print(json.dumps(_with_toolchain(report), ensure_ascii=False,
                         indent=2, sort_keys=True))
        return omega_exit_code(report)
    # V24.1 : --sync-lean-db — import ON-DEMAND d'un pack JSON externe,
    # puis sortie immédiate (jamais appelé implicitement).
    if args.sync_lean_db is not None:
        from lean_library import sync_lean_db
        path = args.sync_lean_db or os.environ.get("AEGIS_LEAN_DB_PATH")
        if not path:
            print(tr("cli.sync_need_path"))
            return 2
        try:
            accepted, rejected, out = sync_lean_db(path, verbose=True)
        except (OSError, ValueError, KeyError) as e:
            print(tr("cli.sync_error", e=e))
            return 2
        print(tr("cli.sync_done", accepted=accepted, rejected=rejected,
                 path=out))
        return 0
    # 0.4.1 : --mine-rules — mineur hors-ligne « Ruler/babble », puis
    # sortie immédiate (jamais appelé implicitement ; aucun oracle externe
    # sans --mine-rules-prove, et une règle UNPROVED n'est jamais applicable).
    if args.mine_rules and args.mine_rules > 0:
        from rulepack import export_pack, load_pack, mine_pack
        out_path = args.mine_rules_out
        exclude = set()
        if os.path.isfile(out_path):
            try:
                exclude = {r.get("key")
                           for r in load_pack(out_path, proved_only=False)}
            except (OSError, ValueError, KeyError):
                exclude = set()
        rules, stats = mine_pack(budget_specs=args.mine_rules,
                                 width=args.width,
                                 prove=bool(args.mine_rules_prove),
                                 exclude_keys=exclude)
        export_pack(rules, out_path)
        print(tr("cli.mine_rules_done", examined=stats["examined"],
                 candidates=stats["candidates"], proved=stats["proved"],
                 path=out_path))
        return 0
    # V24.1 : plan de ressources (profil + surcharges) — borne la RECHERCHE
    # (threads, budgets), jamais les oracles. extreme active les
    # accélérateurs opt-in via l'environnement (AEGIS_KB, MULTIWIDTH, SIMD).
    plan = resolve_resource_plan(profile=args.profile, max_ram_mb=args.max_ram_mb,
                                 threads=args.engine_threads,
                                 node_budget=args.node_budget,
                                 smt_budget=args.smt_budget)
    apply_resource_plan(plan)
    args._plan = plan
    if args.fresh_cache:
        import tempfile
        os.environ["AEGIS_CACHE"] = os.path.join(tempfile.mkdtemp(prefix="aegis_cache_"), "verified_cache.json")
    if args.free_consts < 0 or args.free_consts > 4:
        print(tr("cli.free_consts_range")); return 2
    if args.engine_threads is not None and args.engine_threads < 1:
        print(tr("cli.engine_threads_range")); return 2
    if args.fast and args.exhaustive:
        print(tr("cli.fast_exclusive")); return 2
    if args.ll_flags:
        os.environ["AEGIS_LLVM_FLAGS"] = "1"
    if args.export_rules:
        from rulepack import load_proved_rules, export_instcombine, export_isle
        rs = load_proved_rules()
        os.makedirs(args.export_rules, exist_ok=True)
        with open(os.path.join(args.export_rules, "aegis_instcombine.inc"),
                  "w", encoding="utf-8") as f:
            f.write(export_instcombine(rs, None))
        with open(os.path.join(args.export_rules, "aegis_rules.isle"),
                  "w", encoding="utf-8") as f:
            f.write(export_isle(rs))
        print(tr("cli.export_rules_done", n=len(rs)))
        return 0
    if args.rewrite_ir and not getattr(args, "llvm_pass", None) and (
            not args.scan_file or not args.scan_file.lower().endswith(".ll")):
        print(tr("cli.rewrite_requires_scan"))
        return 2
    if args.prove_inverse:
        return _run_prove_inverse(args)
    if args.source and (args.expr or args.spec or args.wat or args.ll
                        or args.scan_file or getattr(args, "llvm_pass", None)):
        print("--source ne peut pas être combiné avec une autre entrée")
        return 2
    if args.emit_patch and not args.source:
        print("--emit-patch exige --source FICHIER.c ou FICHIER.rs")
        return 2
    if args.source and not args.source.lower().endswith((".c", ".rs", ".rust")):
        print("--source attend un fichier C ou Rust")
        return 2
    if args.emit_edge_tests and not args.emit_edge_tests.lower().endswith(
            (".c", ".rs", ".rust")):
        print("--emit-edge-tests attend une extension .c, .rs ou .rust")
        return 2
    if not (args.expr or args.spec or args.wat or args.ll or args.scan_file
            or getattr(args, "llvm_pass", None) or getattr(args, "source", None)):
        ap.error(tr("cli.source_required"))
    if getattr(args, "llvm_pass", None):
        return _run_llvm_pass(args)
    if (args.emit_c or args.emit_rust) and args.scan_file:
        print(tr("cli.emit_single_target"))
        return 2
    if args.emit_simd_c or args.emit_simd_rust:
        if args.scan_file:
            print(tr("cli.simd_scanfile_warn"))
        elif args.width not in (128, 256, 512):
            print(tr("cli.simd_width_warn", width=args.width))
    if args.scan_file and (args.emit_patch or args.energy_report
                           or args.emit_edge_tests):
        print("ces options demandent une optimisation scalaire unique")
        return 2
    if args.scan_file:
        return _run_scan(args)
    out = args.out or "Optimized.lean"
    demanded = _parse_demanded(args.demanded)
    cfg = None
    args._source_program = None
    if args.expr:
        from frontend import parse_expr
        mask = mask_for(args.width)
        consts = [int(c, 0) & mask for c in args.consts.split(",") if c.strip()]
        spec_prog, consts, n_inputs = parse_expr(args.expr, args.arity, extra_consts=consts, width=args.width)
    elif args.spec:
        from ir import parse_spec_ir
        spec_prog = parse_spec_ir(args.spec); n_inputs = args.arity
        mask = mask_for(args.width)
        consts = [int(c, 0) & mask for c in args.consts.split(",") if c.strip()]
    elif args.wat:
        try:
            with open(args.wat, encoding="utf-8") as handle:
                wat_text = handle.read()
            if "v128" in wat_text:
                from wasm_simd import parse_wasm_simd
                spec_prog, consts, n_inputs = parse_wasm_simd(wat_text)
                args.width = 128
            else:
                from frontend import parse_wat
                spec_prog, consts, n_inputs = parse_wat(wat_text)
        except (OSError, ValueError) as exc:
            print(f"--wat: {exc}")
            return 2
    elif args.ll:
        from frontend import parse_ll
        try:
            with open(args.ll, encoding="utf-8") as handle:
                spec_prog, consts, n_inputs, cfg = parse_ll(handle.read(),
                                                            return_cfg=True)
        except (OSError, ValueError) as exc:
            print(f"--ll: {exc}")
            return 2
    else:
        from source_tools import program_from_path
        try:
            program = program_from_path(args.source, name=args.name,
                                        hot_only=args.hot_only)
        except (OSError, ValueError) as exc:
            print(f"--source: {exc}")
            return 2
        spec_prog, consts, n_inputs = program["prog"], program["consts"], program["n_inputs"]
        args.width = program["width"]
        args._source_program = program
    if 0 not in consts:
        consts = [0] + consts
    if 1 not in consts:
        consts = [consts[0], 1] + consts[1:]
    if args.suggest_assumes:
        from source_tools import load_bank_cex, load_cex, suggest_assumptions
        try:
            cexs = (load_cex(args.cex, n_inputs, args.width) if args.cex
                    else load_bank_cex(args.width, n_inputs))
        except (OSError, ValueError) as exc:
            print(f"--suggest-assumes: {exc}")
            return 2
        _report_json({"status": "OK" if cexs else "NO_CEX",
                      "suggestions": suggest_assumptions(cexs, n_inputs, args.width)}, args)
        return 0
    if args.ai_propose:
        from ai_propose import propose
        report = propose(spec_prog, consts, n_inputs, args.width,
                         command=args.ai_command)
        _report_json(report, args)
        return 0 if report.get("candidates") else 2
    if args.deobfuscate_mba:
        from mba import deobfuscate_program
        report = deobfuscate_program(spec_prog, consts, n_inputs, args.width)
        _report_json(report, args)
        return 0 if report.get("status") in ("PROVED", "SMT_VERIFIED") else 2
    if args.emit_simd_c or args.emit_simd_rust:
        from emit_simd import SIMD_ALLOWED
        bad_ops = sorted({p[0] for p in spec_prog if p[0] not in SIMD_ALLOWED})
        if bad_ops:
            print(tr("cli.simd_ops_warn", ops=", ".join(bad_ops)))
    name = args.name or _auto_name(spec_prog)
    spec_cost = prog_cost(spec_prog)
    print("═" * 70)
    print(tr("cli.header", name=name, spec_cost=spec_cost, n_inputs=n_inputs,
             width=args.width))
    print(tr("cli.consts_line", consts=consts))
    print(tr("cli.telemetry_line", profile=plan["profile"],
             threads=plan["threads"], ram=plan["ram_cap_mb"],
             nodes=_fmt_nodes(plan["node_budget"]), smt=plan["smt_budget"],
             seen=plan["seen_bits"]))
    if bool(args.lean_db):
        print(tr("cli.lean_db_on"))
    print("═" * 70)
    res = optimize(spec_prog, consts, n_inputs, name=name, max_cost=args.max_cost,
                   smt_instrs=args.smt_instrs, use_cache=not args.no_cache, width=args.width,
                   cfg_label=cfg,
                   free_consts=args.free_consts, demanded=demanded, engine_threads=args.engine_threads,
                   race=not args.no_race, use_sketch=args.sketch,
                   # 0.4.3 : le DÉFAUT est le mode Anytime borné (fast=False)
                   # — cascade Algébrique → borne inférieure → Rust (2s) →
                   # Lean 4. --fast reste opt-in (saut de la passe Rust/SMT
                   # dès gain d'étage 0). --exhaustive : recherche complète
                   # sans limite de temps (budget Anytime illimité).
                   # --strict-tcb : la recherche complète est OBLIGATOIRE
                   # (un PROVED fast-path ne démontre pas la chaîne
                   # différentielle). --fast explicite + --strict-tcb est
                   # gardé tel quel : le pipeline REFUSE alors tout PROVED
                   # fast-path (verdict=REJECTED, reason=
                   # strict_fast_path_refused, code de sortie 2).
                   fast=bool(args.fast),
                   anytime_budget=(0 if args.exhaustive else None),
                   mca_cpu=getattr(args, "mca_cpu", None),
                   node_budget=plan["node_budget"],
                   smt_time_budget=plan["smt_budget"],
                   seen_bits=plan["seen_bits"],
                   proof_mode=args.proof_mode,
                   arch=getattr(args, "arch", None),
                   constant_time=bool(args.constant_time),
                   certify_ct=bool(getattr(args, "certify_ct", False)),
                   secret_inputs=_secret_inputs,
                   use_lean_db=bool(args.lean_db),
                   trust_cache=bool(args.trust_cache))
    print(tr("cli.status_line", status=res["status"]))
    if args.energy_report and res.get("prog") is not None:
        from impact import energy_report
        report = energy_report(spec_prog, consts, res["prog"], res["consts"],
                               n_inputs, args.width, args.arch or "x86_64_zen4")
        res["energy_report"] = report
        if not args.json:
            print(json.dumps(report, ensure_ascii=False, sort_keys=True,
                             default=str))
    if res["status"] in ("PROVED", "CACHED", "CACHED_EXHAUSTIVE", "CANDIDATE"):
        gain = 100 * (1 - res["cost"] / spec_cost) if spec_cost else 0
        print(tr("cli.cost_line", spec_cost=spec_cost, cost=res["cost"],
                 gain=f"{gain:.0f}", stage=res["stage"]))
        print(tr("cli.proof_line", lean_s=res["lean_s"]))
        # 0.4.4 — minimalité prouvée automatique : le message reflète le
        # niveau réel établi par le pipeline (borne inférieure mathématique
        # atteinte / espace épuisé), jamais un claim absolu non prouvé.
        _mini = res.get("minimality")
        if _mini == "proved_optimal_lower_bound":
            print(tr("cli.minimality_proved_lb"))
        elif _mini == "space_exhausted":
            print(tr("cli.minimality_proved_space"))
        else:
            print(tr("cli.minimality_note"))
        ua = res.get("uarch")
        if ua and ua.get("ok"):
            print(tr("cli.uarch_line", arch=ua["arch"],
                     cycles=ua["after"]["cycles"],
                     crit=ua["after"]["critical_path"],
                     uops=ua["after"]["uops"],
                     energy=ua["after"]["energy_pj"],
                     before=ua["before"]["cycles"]))
        elif ua:
            print(tr("cli.uarch_none", codes=",".join(ua.get("codes") or [])))
        if getattr(args, "bench_vs_llvm", False):
            # V25 : gain matériel exact avant/après via llvm-mca (fail-soft).
            try:
                from mca_cost import bench_before_after
                bench = bench_before_after(spec_prog, consts, res["prog"],
                                           res["consts"], n_inputs,
                                           args.width,
                                           cpu=getattr(args, "mca_cpu", None))
            except Exception:
                bench = None
            if bench is None:
                print(tr("cli.bench_none"))
            else:
                print(tr("cli.bench_before", rt=bench["before"][0],
                         cycles=bench["before"][1], cpu=bench["cpu"]))
                print(tr("cli.bench_after", rt=bench["after"][0],
                         cycles=bench["after"][1]))
                print(tr("cli.bench_gain", rt=bench["gain_rthroughput"],
                         cycles=bench["gain_cycles"],
                         uops=bench["gain_uops"]))
    elif res["status"] == "FAILED":
        print(tr("cli.failed_note1"))
        print(tr("cli.failed_note2"))
        # V22.2 : diagnostic actionnable (n'affaiblit jamais le statut).
        diag = res.get("diagnosis") or {}
        if diag.get("code"):
            print(tr("diagnose.header", code=diag["code"]))
            print(tr(diag["hint_key"], **diag.get("params", {})))
            if diag.get("suggestion"):
                print(tr("diagnose.suggestion_cmd", cmd=diag["suggestion"]))
    print(tr("cli.time_line", s=res["seconds"]))
    if res["status"] not in ("PROVED", "CACHED", "CACHED_EXHAUSTIVE", "CANDIDATE") or res["prog"] is None:
        print(tr("cli.no_artifact", status=res["status"]))
        _write_json(args, name, spec_cost, res, "NO_ARTIFACT", False)
        return _require_exit(args, res, 2, lean_status="NO_ARTIFACT")
    actual_cost = prog_cost(res["prog"])
    if actual_cost != res["cost"]:
        print(tr("cli.cost_mismatch", engine_cost=res["cost"], ir_cost=actual_cost))
        _write_json(args, name, spec_cost, res, "COST_MISMATCH", False); return 3
    if (getattr(args, "prove_all_widths", False) and args.width in (8, 16, 32, 64)
            and res["status"] in ("PROVED", "CACHED", "CACHED_EXHAUSTIVE")):
        # V24 : preuve multi-largeur en lot — uniquement après une optimisation
        # scalaire prouvée ; seules les largeurs réellement prouvées OK par
        # Lean 4 sont enregistrées (fail-closed, cf. B5).
        from lean_judge import certify_widths, certify_polymorphic_ex
        def _t_for(w):
            return prog_to_lean(spec_prog, consts, n_inputs, None, w)
        def _c_for(w):
            return prog_to_lean(res["prog"], res["consts"], n_inputs, None, w)
        # 0.4.1 — d'abord la preuve PARAMÉTRIQUE ∀ (w : Nat) (toNat + omega,
        # puis bv_decide) : une seule preuve vaut pour toute largeur là où
        # Minotaur/Alive2 re-prouvent largeur par largeur. Fail-closed :
        # seules les preuves réellement acceptées par Lean sont enregistrées ;
        # sans OK polymorphe, repli sur la preuve largeur par largeur (B5).
        poly_status, _poly_info, poly_mode = certify_polymorphic_ex(
            name, _t_for(args.width), _c_for(args.width), n_inputs)
        proved_ws = None
        if poly_status == "OK":
            print(tr("cli.prove_widths_done",
                     widths=f"∀ (w : Nat) [mode={poly_mode}]"))
            try:
                from egraph import record_rule
                record_rule(name, spec_prog, consts, res["prog"], res["consts"],
                            n_inputs, build_lean(name, _t_for(args.width),
                                                 _c_for(args.width), n_inputs,
                                                 width=args.width),
                            width=args.width, widths=(8, 16, 32, 64),
                            proof_scope="PARAMETRIC_LEAN_OK")
            except Exception:
                pass
        else:
            proved_ws = certify_widths(name, _t_for, _c_for, n_inputs,
                                       widths=(8, 16, 32, 64))
        if proved_ws:
            try:
                from egraph import record_rule
                record_rule(name, spec_prog, consts, res["prog"], res["consts"],
                            n_inputs, build_lean(name, _t_for(args.width),
                                                 _c_for(args.width), n_inputs,
                                                 width=args.width),
                            width=args.width, widths=proved_ws,
                            proof_scope="WIDTHS_LEAN_OK")
            except Exception:
                pass
            print(tr("cli.prove_widths_done", widths=proved_ws))
        else:
            print(tr("cli.prove_widths_none"))
    entries = [(name, prog_to_lean(spec_prog, consts, n_inputs, None, args.width),
                prog_to_lean(res["prog"], res["consts"], n_inputs, None, args.width), n_inputs,
                f"coût={actual_cost} étage={res['stage']} width={args.width}")]
    # La preuve n'est jamais affaiblie : si le pipeline a déjà prouvé avec la
    # config renforcée (BV_BOOST_CFG / acNf dans le fichier renvoyé), on
    # construit directement la suite boostée — pas de tentative standard
    # condamnée à refaire le même épuisement du solveur SAT interne.
    # P0.1 : sur le chemin nat, la re-vérification finale rejoue le mode qui
    # a RÉELLEMENT prouvé côté pipeline (proof_mode) — sinon l'export
    # re-jouerait le mode nat inline que le kernel vient de rejeter.
    res_lean = str(res.get("lean") or "")
    nat_mode = res.get("proof_mode")
    if "BV_BOOST_CFG" in res_lean or "acNf := true" in res_lean:
        code = build_suite(entries, args.width, boost=True)
    elif nat_mode in ("nat", "split", "bv", "ring") and nat_mode != "nat":
        code = build_suite(entries, args.width, nat_mode=nat_mode)
    else:
        code = build_suite(entries, args.width)
    out_dir = os.path.dirname(os.path.abspath(out))
    import tempfile
    fd, tmp_path = tempfile.mkstemp(prefix="aegis_check_", suffix=".lean", dir=out_dir)
    os.close(fd)
    try:
        status, info, _ = run_lean(code, tmp_path, n_inputs, keep=True)
        if status != "OK" and _is_solver_exhaustion(info):
            # V24.1.1 : épuisement du solveur SAT interne (timeout SAT /
            # maxheartbeats) — une seule relance avec la config renforcée
            # (bv_decide boost + acNf). C'est cette relance qui garantit
            # qu'un mul_315 légitime écrit son .lean et retourne 0. Le
            # statut reste honnête : jamais de OK sans preuve complète.
            # 0.4.1 : nat_mode="bv" escalade AUSSI les entrées nat/ring
            # (constdiv/constmul) vers bv_decide renforcé — dernier maillon
            # de la chaîne d'escalade P0.1, jamais un affaiblissement.
            code = build_suite(entries, args.width, boost=True, nat_mode="bv")
            status, info, _ = run_lean(code, tmp_path, n_inputs, keep=True)
        if status != "OK":
            print(tr("cli.artifact_refused", status=status,
                     info=_format_lean_info(info)))
            _write_json(args, name, spec_cost, res, status, False)
            return _require_exit(args, res, 4, lean_status=status)

        # ── V20 : export C/Rust — génération EN MÉMOIRE avant toute écriture.
        # Lean vient d'être re-vérifié OK ci-dessus : le statut est PROVED
        # de fait. Tout refus (SIMD, shift non constant, SSA invalide)
        # n'écrit AUCUN fichier, pas même le .lean.
        proved = dict(res)
        proved["status"] = "PROVED"
        proved["lean"] = code
        proved["name"] = name
        proved["width"] = args.width
        proved["n_inputs"] = n_inputs
        emit_jobs = []
        if args.emit_c or args.emit_rust:
            from emitcode import EmitRefused, emit_c, emit_rust, write_emitted
            try:
                if args.emit_c:
                    emit_c(proved, n_inputs, name=name, width=args.width)
                if args.emit_rust:
                    emit_rust(proved, n_inputs, name=name, width=args.width)
            except EmitRefused as exc:
                print(tr("cli.export_refused", exc=exc))
                _write_json(args, name, spec_cost, res, "EMIT_REFUSED", False)
                return 2
            if args.emit_c:
                emit_jobs.append((args.emit_c, "c"))
            if args.emit_rust:
                emit_jobs.append((args.emit_rust, "rust"))

        # ── V21.3 : export SIMD intrinsics (fail-closed) ──
        if args.emit_simd_c or args.emit_simd_rust:
            from emit_simd import SimdEmitRefused, write_simd
            try:
                proved_simd = dict(res)
                proved_simd["status"] = "PROVED"
                proved_simd["lean"] = code
                if args.emit_simd_c:
                    write_simd(proved_simd, args.emit_simd_c, "c", n_inputs, name)
                if args.emit_simd_rust:
                    write_simd(proved_simd, args.emit_simd_rust, "rust", n_inputs, name)
            except SimdEmitRefused as exc:
                print(tr("cli.simd_refused", exc=exc))
                _write_json(args, name, spec_cost, res, "SIMD_REFUSED", False)
                return 2
        # ── V21.3 : optimalité scopée (jamais absolue) ──
        if args.prove_optimal:
            from optimal import prove_optimal_in_space
            st_opt, cert_opt = prove_optimal_in_space(
                spec_prog, consts, n_inputs, actual_cost, width=args.width)
            print(tr("cli.optimality_line", status=st_opt))
            res["optimality"] = {"status": st_opt, "certificate": cert_opt}

        patch_report = None
        if args.emit_patch:
            from source_tools import make_patch
            source_name = (args._source_program["function"].name
                           if args._source_program else args.name)
            try:
                patch_report = make_patch(args.source, proved,
                                          args.emit_patch, source_name)
            except Exception as exc:
                print(f"--emit-patch: {exc}")
                _write_json(args, name, spec_cost, res, "PATCH_REFUSED", False)
                return 2
        edge_source = None
        if args.emit_edge_tests:
            from impact import edge_test_source
            language = ("rust" if args.emit_edge_tests.lower().endswith((".rs", ".rust"))
                        else "c")
            try:
                edge_source = edge_test_source(
                    proved, n_inputs, args.width, language,
                    cexs=res.get("cexs", []))
            except Exception as exc:
                print(f"--emit-edge-tests: {exc}")
                _write_json(args, name, spec_cost, res, "EDGE_TESTS_REFUSED", False)
                return 2
        os.replace(tmp_path, out)
        tmp_path = None
        print(tr("cli.artifact_ok", out=out))
        if patch_report is not None:
            print(json.dumps(patch_report, ensure_ascii=False, sort_keys=True))
        if edge_source is not None:
            from impact import write_edge_test_source
            write_edge_test_source(edge_source, args.emit_edge_tests)
            print(f"tests aux limites → {args.emit_edge_tests}")
        for path_emit, lang in emit_jobs:
            write_emitted(proved, path_emit, lang, n_inputs,
                          name=name, width=args.width)
            print(tr("cli.export_ok", path=path_emit, lang=lang))
        # ── 0.4.8 : pack Proof-Carrying Code (--emit-pcc, fail-closed) ──
        # Le pack embarque le code émis EN MÉMOIRE (C99/Rust — None si
        # l'émission est refusée), l'IR canonique, la source du théorème
        # Lean re-vérifié OK ci-dessus et l'empreinte SHA-256 liée.
        if args.emit_pcc:
            from pcc_bundle import emit_pcc_bundle
            from emitcode import EmitRefused, emit_c, emit_rust
            _proved = dict(res)
            _proved["status"] = "PROVED"
            _proved["lean"] = code
            try:
                try:
                    _code_c = emit_c(_proved, n_inputs, name=name,
                                     width=args.width)
                except EmitRefused:
                    _code_c = None
                try:
                    _code_rust = emit_rust(_proved, n_inputs, name=name,
                                           width=args.width)
                except EmitRefused:
                    _code_rust = None
                emit_pcc_bundle(
                    args.emit_pcc, name=name, status="PROVED",
                    width=args.width, n_inputs=n_inputs,
                    spec_prog=spec_prog, spec_consts=consts,
                    cand_prog=res["prog"], cand_consts=res["consts"],
                    lean_source=code, proof_mode=res.get("proof_mode"),
                    poly_proof=res.get("poly_proof"),
                    ct_report=res.get("ct"),
                    secret_inputs=_secret_inputs,
                    code_c=_code_c, code_rust=_code_rust,
                    cost=res["cost"], spec_cost=spec_cost,
                    seconds=res.get("seconds"))
            except (EmitRefused, ValueError, OSError) as exc:
                print(tr("cli.pcc_refused", exc=exc))
                _write_json(args, name, spec_cost, res, "PCC_REFUSED", False)
                return 2
            print(tr("cli.pcc_ok", path=args.emit_pcc))
        _write_json(args, name, spec_cost, res, "OK", True, artifact=out)
        return 0
    finally:
        if tmp_path and os.path.exists(tmp_path):
            os.remove(tmp_path)


if __name__ == "__main__":
    sys.exit(main())
