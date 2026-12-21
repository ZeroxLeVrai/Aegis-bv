#!/usr/bin/env python3
"""Interface interactive Aegis-bv — menu tout-en-un (aegis-menu).

Six modes ; le Mode 1 propose largeur, constantes magiques, demanded auto et
scan de fichier complet. Option `L` : bascule de langue EN/FR à chaud.
Fonctionne dans Colab ou terminal.
"""

import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "aegis_bv"))

from i18n import get_lang, select_language_interactive, set_lang, tr  # noqa: E402

MASK = (1 << 64) - 1


def _use_color():
    if os.environ.get("NO_COLOR"):
        return False
    if sys.stdout.isatty():
        return True
    return "COLAB_RELEASE_TAG" in os.environ or "google.colab" in sys.modules


_USE_COLOR = _use_color()


def _c(code, text):
    return f"\033[{code}m{text}\033[0m" if _USE_COLOR else text


def good(msg): return _c("92", msg)
def bad(msg): return _c("91", msg)
def warn(msg): return _c("93", msg)
def title(msg): return _c("1;96", msg)


def banner(title_):
    # V22.2 : padding AVANT la couleur ANSI — sinon les codes d'échappement
    # sont comptés dans la largeur et la bordure droite ║ se décale.
    t = title(f"{title_:<60}")
    print("\n╔" + "═" * 62 + "╗")
    print(f"║ {t} ║")
    print("╚" + "═" * 62 + "╝")


def _menu_box():
    w = 59
    top = "  ┌" + "─" * 62 + "┐"
    sep = "  ├" + "─" * 62 + "┤"
    bot = "  └" + "─" * 62 + "┘"

    def row(s):
        return "  │   " + s[:w].ljust(w) + "│"

    lines = [top, row(tr("menu.box_title")), sep]
    for key in ("menu.entry1", "menu.entry2", "menu.entry3", "menu.entry4",
                "menu.entry5", "menu.entry6", "menu.entry_lang", "menu.entry_q"):
        lines.append(row(tr(key)))
    lines.append(bot)
    return "\n".join(lines) + "\n"


# Compat : version figée (langue par défaut) pour les usages historiques.
MENU = _menu_box()


def ask_int(prompt, default=None, min_value=0):
    txt = input(prompt).strip().replace(" ", "")
    if not txt and default is not None:
        return default
    try:
        v = int(txt, 0)
    except ValueError:
        print(warn(tr("menu.invalid_input")))
        return ask_int(prompt, default, min_value)
    if v < min_value:
        print(warn(tr("menu.negative_refused", min_value=min_value)))
        return ask_int(prompt, default, min_value)
    return v & MASK


def ask_restart():
    return input(tr("menu.restart_prompt")).strip().lower() != "q"


def mode_optimize():
    banner(tr("menu.mode1_banner"))
    print(tr("menu.mode1_desc1"))
    print(tr("menu.mode1_desc2"))
    print(tr("menu.mode1_fast_note"))
    print(tr("menu.mode1_choice_a"))
    print(tr("menu.mode1_choice_b"))
    print(tr("menu.mode1_choice_c"))
    print(tr("menu.mode1_choice_d"))
    choice = input(tr("menu.mode1_prompt")).strip().lower()
    from cli import main as cli_main
    if choice == "d":
        path = input(tr("menu.scan_path_prompt")).strip()
        cli_main(["--scan-file", path, "--out", "Certified_Project.lean",
                  "--profile", _ask_profile()])
        return
    width = input(tr("menu.width_prompt")).strip() or "64"
    fc = input(tr("menu.free_consts_prompt")).strip() or "0"
    common = ["--width", width, "--free-consts", fc, "--demanded", "auto",
              "--profile", _ask_profile()]
    if choice == "a":
        expr = input(tr("menu.expr_prompt")).strip() or "(x ^ (x & (x - 1)))"
        arity = 2 if "y" in expr else 1
        consts = input(tr("menu.consts_prompt")).strip() or "0,1"
        mc = input(tr("menu.max_cost_prompt")).strip() or "4"
        cli_main(["--expr", expr, "--arity", str(arity), "--consts", consts,
                  "--max-cost", mc, "--smt-instrs", mc, "--name", "menu",
                  "--out", "Optimized.lean", *common])
    elif choice in ("b", "c"):
        path = input(tr("menu.file_path_prompt")).strip()
        flag = "--wat" if choice == "b" else "--ll"
        cli_main([flag, path, "--out", "Optimized.lean", *common])
    else:
        print(tr("menu.unknown_choice_short"))


def _ask_profile():
    """V24.1 : profil de puissance (entrée libre, défaut balanced)."""
    prof = input(tr("menu.profile_prompt")).strip().lower()
    return prof if prof in ("eco", "balanced", "max", "extreme") else "balanced"


def popcount(v):
    return bin(v).count("1")


def mode_analyze():
    banner(tr("menu.mode2_banner"))
    print(tr("menu.mode2_desc"))
    v = ask_int(tr("menu.analyze_prompt"))
    b = format(v, "064b")
    print(tr("menu.an_dec", v=v))
    print(tr("menu.an_hex", v=v))
    print(tr("menu.an_bin", b0=b[:8], b1=b[8:16], b2=b[16:24], b3=b[24:32]))
    print(tr("menu.an_bin2", b4=b[32:40], b5=b[40:48], b6=b[48:56], b7=b[56:64]))
    pc = popcount(v)
    print(tr("menu.an_popcount", pc=pc))
    print(tr("menu.an_zeros", z=64 - pc))
    print(tr("menu.an_parity", p=pc & 1))
    print(tr("menu.an_bits", bits=[i for i in range(64) if (v >> i) & 1]))
    low = v & (~v + 1 & MASK)
    print(tr("menu.an_lsb", low=low, lowx=f"{low:X}"))
    print(tr("menu.an_trailing", t=(low.bit_length() - 1) if v else 64))
    print(tr("menu.an_leading", l=64 - v.bit_length() if v else 64))
    if v:
        k = ask_int(tr("menu.rot_prompt"), default=7) & 63
        rl = ((v << k) | (v >> (64 - k))) & MASK if k else v
        rr = ((v >> k) | (v << (64 - k))) & MASK if k else v
        print(tr("menu.an_rotl", k=k, rl=f"{rl:016X}", pcl=popcount(rl)))
        print(tr("menu.an_rotr", k=k, rr=f"{rr:016X}", pcr=popcount(rr)))
    print(tr("menu.an_clear_low", v=v & (v - 1)))
    print(tr("menu.an_invert", v=~v & MASK))


def mode_scan():
    banner(tr("menu.mode3_banner"))
    print(tr("menu.mode3_desc"))
    a = ask_int(tr("menu.range_start_prompt"))
    b = ask_int(tr("menu.range_end_prompt"), default=a + 99)
    if b < a:
        a, b = b, a
    n = b - a + 1
    if n > 1_000_000:
        print(tr("menu.range_too_big", n=n))
        b = a + 999_999; n = 1_000_000
    counts = [popcount(v) for v in range(a, b + 1)]
    total = sum(counts)
    print(tr("menu.range_shown", a=a, b=b, n=n))
    print(tr("menu.range_total", total=total))
    print(tr("menu.range_mean", mean=total / n))
    print(tr("menu.range_minmax", mn=min(counts), mx=max(counts)))
    perfect = [v for v, c in zip(range(a, b + 1), counts) if c == 1]
    suffix = (f" → {perfect[:8]}{' …' if len(perfect) > 8 else ''}" if perfect else "")
    print(tr("menu.range_powers", n=len(perfect), suffix=suffix))
    print(tr("menu.range_hist"))
    hist = {}
    for c in counts:
        hist[c] = hist.get(c, 0) + 1
    scale = 40 / max(hist.values())
    for c in sorted(hist):
        print(f"    {c:2d} │ {'█' * max(1, round(hist[c] * scale))} {hist[c]}")
    if input(tr("menu.range_detail_prompt")).strip().lower() == "o":
        for v, c in zip(range(a, b + 1), counts):
            sfx = tr("menu.power_of_two_suffix") if c == 1 else ""
            print(tr("menu.range_detail_row", v=v, vh=f"{v:08X}", c=c, suffix=sfx))


def scan_constant(k, max_cost=4, node_budget=20_000_000, timeout=20, engine_fn=None, verify_fn=None):
    """Recherche bornée d'une expression sans mul pour x*k. Coût recalculé.
    L'optimalité n'est PAS établie (recherche bornée)."""
    if engine_fn is None:
        import engine as _engine
        engine_fn = _engine.run_engine
    if verify_fn is None:
        from smt_synth import symbolic_equiv_ir
        verify_fn = symbolic_equiv_ir
    if k == 0:
        return ("ZERO", 0, None)
    if k == 1:
        return ("IDENTITY", 0, None)
    from ir import MASK as IR_MASK, parse_spec_ir, prog_cost
    consts = list(dict.fromkeys(list(range(64)) + [k & IR_MASK]))
    k_reg = 1 + consts.index(k & IR_MASK)
    spec = parse_spec_ir(f"mul:0,{k_reg}")
    try:
        prog, _cost, status = engine_fn(spec, consts, 1, max_cost=max_cost, node_budget=node_budget,
                                        retry_noseen=False, timeout=timeout, threads=1)
    except Exception as e:
        print(tr("menu.const_engine_error", k=k, etype=type(e).__name__, e=e))
        return ("ERROR", None, None)
    if prog is None:
        if status in ("BUDGET_EXHAUSTED", "TIMEOUT", "EXHAUSTED_NO_CANDIDATE"):
            return (status, None, None)
        return ("NOT_FOUND_WITHIN_BUDGET", None, None)
    actual = prog_cost(prog)
    try:
        ok, _cex = verify_fn(prog, spec, consts, 1)
    except Exception as e:
        print(tr("menu.const_verify_error", k=k, etype=type(e).__name__))
        return ("ERROR", actual, prog)
    if ok:
        return ("EQUIVALENT_PROVED", actual, prog)
    return ("CANDIDATE_REJECTED", actual, prog)


def mode_scan_consts():
    banner(tr("menu.mode5_banner"))
    print(tr("menu.mode5_desc1"))
    print(tr("menu.mode5_desc2"))
    print(tr("menu.mode5_desc3"))
    print(tr("menu.mode5_desc4"))
    print(tr("menu.mode5_desc5"))
    print(tr("menu.mode5_desc6"))
    print(tr("menu.mode5_desc7"))
    print()
    a = ask_int(tr("menu.const_start_prompt"), default=1)
    b = ask_int(tr("menu.const_end_prompt"), default=64)
    if b < a:
        a, b = b, a
    n = b - a + 1
    if n > 1024:
        print(tr("menu.consts_truncated", n=n)); b = a + 1023; n = 1024
    from concurrent.futures import ThreadPoolExecutor
    print(tr("menu.consts_searching", n=n, par=min(5, (os.cpu_count() or 1))))
    results = []; done = 0
    with ThreadPoolExecutor(max_workers=min(5, (os.cpu_count() or 1))) as ex:
        for k, st, c, _prog in ex.map(lambda k: (k, *scan_constant(k)), range(a, b + 1)):
            results.append((k, st, c)); done += 1
            if done % max(1, n // 10) == 0 or done == n:
                print(tr("menu.progress", done=done, n=n))
    proved = [(k, c) for k, st, c in results if st == "EQUIVALENT_PROVED"]
    trivial = [(k, st) for k, st, _c in results if st in ("ZERO", "IDENTITY")]
    not_found = [(k, st) for k, st, _c in results if st in ("NOT_FOUND_WITHIN_BUDGET", "BUDGET_EXHAUSTED", "TIMEOUT", "EXHAUSTED_NO_CANDIDATE")]
    rejected = [(k, st) for k, st, _c in results if st in ("CANDIDATE_REJECTED", "ERROR")]
    if proved:
        by_cost = {}
        for k, c in proved:
            by_cost.setdefault(c, []).append(k)
        print(tr("menu.cost_table_header"))
        print("  ─────────────╫" + "─" * 50)
        for c in sorted(by_cost):
            ks = by_cost[c]
            head = ", ".join(str(k) for k in ks[:12])
            more = f" … (+{len(ks) - 12})" if len(ks) > 12 else ""
            print(tr("menu.cost_row", c=c, ks=f"{head}{more}"))
        print(tr("menu.cost_hist_title"))
        scale = 40 / max(len(v) for v in by_cost.values())
        for c in sorted(by_cost):
            print(tr("menu.cost_hist_row", c=c,
                     bars='█' * max(1, round(len(by_cost[c]) * scale)), n=len(by_cost[c])))
    if trivial:
        heads = ", ".join(f"{k} ({st})" for k, st in trivial[:12])
        more = f" … (+{len(trivial) - 12})" if len(trivial) > 12 else ""
        print(tr("menu.trivial_cases", heads=heads, more=more))
    if not_found:
        print(warn(tr("menu.consts_not_found", n=len(not_found))))
    if rejected:
        print(warn(tr("menu.consts_rejected", n=len(rejected))))
    if proved:
        cheap = sum(1 for _, c in proved if c <= 2)
        print(good(tr("menu.consts_cheap", cheap=cheap, n=n)))
        print(tr("menu.consts_cheap_note"))
    print(tr("menu.cost_note1"))
    print(tr("menu.cost_note2"))


def mode_demo():
    banner(tr("menu.mode4_banner"))
    print(tr("menu.mode4_desc"))
    from colab_setup import DEMOS, run_demo
    ok = 0
    for name, args in DEMOS:
        try:
            ok += run_demo(name, args)
        except Exception as e:
            print(tr("menu.demo_error", name=name, etype=type(e).__name__, e=e))
    bilan = good if ok == len(DEMOS) else warn
    print(bilan(tr("menu.demo_result", ok=ok, n=len(DEMOS))))


def mode_about():
    banner(tr("menu.mode6_banner"))
    print(tr("menu.about_text"))


def _toggle_language():
    other = "fr" if get_lang() == "en" else "en"
    set_lang(other, persist=True)   # télécharge l'autre dossier à la demande
    print(good(tr("menu.lang_switched")))


MODES = {"1": mode_optimize, "2": mode_analyze, "3": mode_scan,
         "4": mode_demo, "5": mode_scan_consts, "6": mode_about}


def main(initialized=False):
    # Langue AU TOUT DÉBUT (avant l'installation de l'environnement).
    if not initialized:
        select_language_interactive()
        from colab_setup import install_all
        install_all()
    while True:
        print(_menu_box())
        choice = input(tr("menu.choice_prompt")).strip().lower()
        if choice == "q":
            print(tr("menu.goodbye"))
            return 0
        if choice == "l":
            _toggle_language()
            continue
        fn = MODES.get(choice)
        if fn is None:
            print(warn(tr("menu.unknown_choice"))); continue
        t0 = time.time()
        try:
            fn()
        except KeyboardInterrupt:
            print(tr("menu.interrupted"))
        except Exception as e:
            print(bad(tr("menu.error", etype=type(e).__name__, e=e)))
        print(f"\n({time.time() - t0:.1f}s)")
        if not ask_restart():
            print(tr("menu.goodbye"))
            return 0


if __name__ == "__main__":
    sys.exit(main())
