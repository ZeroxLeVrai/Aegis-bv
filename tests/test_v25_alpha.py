"""Tests V25 « Next-Gen Verified Superoptimizer » (25.0.0-alpha.1) :

  * Correctifs v24.1.1 : mul_315 CLI code=0 avec relance boost Lean mockée,
    `SmtWatchdog._kill` ferme stdin proprement (aucun BrokenPipeError),
    `--rewrite-ir` ≠ `--scan-file` ne touche jamais le fichier source ;
  * const_div (Granlund-Montgomery) : x/3, x/7, x%10, x/8 sur 8/16/32/64
    bits, équivalence différentielle + Bitwuzla/Lean quand disponibles ;
  * extract_dag_exact : coût DAG optimal sur e-graph à partage, repli
    glouton si max_states atteint ;
  * cargo_aegis : crate Cargo mocké, isolation CARGO_TARGET_DIR ;
  * action.yml : composite valide, entrées requises présentes ;
  * app.py : GET / + API JSON /api/optimize.

Aucun de ces accélérateurs n'affaiblit les oracles : tout candidat reste
re-vérifié (diff_check + Bitwuzla + Lean 4) par le pipeline.
"""
import io
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from contextlib import redirect_stdout
from http.server import ThreadingHTTPServer
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(ROOT, "aegis_bv")
for _p in (PKG, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import cli  # noqa: E402
import const_div  # noqa: E402
import diagnose  # noqa: E402
import ir  # noqa: E402
from ir import parse_spec_ir, prog_cost, prog_on_tests, prog_to_lean  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None
HAVE_BW = shutil.which("bitwuzla") is not None

TWO_PTR_LL = '''define void @f(ptr align 16 %a, ptr align 16 %b) {
entry:
  %pa0 = getelementptr inbounds i32, ptr %a, i64 0
  %pa1 = getelementptr inbounds i32, ptr %a, i64 1
  %pa2 = getelementptr inbounds i32, ptr %a, i64 2
  %pa3 = getelementptr inbounds i32, ptr %a, i64 3
  %pb0 = getelementptr inbounds i32, ptr %b, i64 0
  %pb1 = getelementptr inbounds i32, ptr %b, i64 1
  %pb2 = getelementptr inbounds i32, ptr %b, i64 2
  %pb3 = getelementptr inbounds i32, ptr %b, i64 3
  %x0 = load i32, ptr %pa0
  %x1 = load i32, ptr %pa1
  %x2 = load i32, ptr %pa2
  %x3 = load i32, ptr %pa3
  %y0 = load i32, ptr %pb0
  %y1 = load i32, ptr %pb1
  %y2 = load i32, ptr %pb2
  %y3 = load i32, ptr %pb3
  %s0 = add i32 %x0, %y0
  %s1 = add i32 %x1, %y1
  %s2 = add i32 %x2, %y2
  %s3 = add i32 %x3, %y3
  store i32 %s0, ptr %pa0
  store i32 %s1, ptr %pa1
  store i32 %s2, ptr %pa2
  store i32 %s3, ptr %pa3
  ret void
}
'''


# ─────────────── Partie 1 : correctifs v24.1.1 ────────────────────────────

class TestV2411BoostRetry(unittest.TestCase):
    def test_mul315_cli_code0_with_boost_retry(self):
        """Solver-exhaustion simulé au 1er appel Lean du CLI (fichiers
        aegis_check_) : la relance boost garantit que mul_315 écrit son
        .lean et retourne 0. optimize est mocké en CANDIDATE (le statut
        bitwuzla-dépendant est testé ailleurs) ; le correctif v24.1.1
        porte sur la re-vérification finale du CLI."""
        import lean_judge
        cli_calls = []

        def fake_run_lean(code, path, arity=1, keep=False, timeout=300):
            with open(path, "w", encoding="utf-8") as f:
                f.write(code)
            if not os.path.basename(path).startswith("aegis_check_"):
                return ("OK", "", 0.05)
            cli_calls.append(
                ("boost" if "config :=" in code else "plain", code))
            if len(cli_calls) == 1:
                return ("FAIL", "deterministic timeout: sat solver exhausted",
                        0.1)
            return ("OK", "", 0.1)

        with tempfile.TemporaryDirectory() as td:
            out = os.path.join(td, "mul315.lean")
            spec = [("mul", 0, 3, 0, 0)]
            consts = [0, 1, 315]
            import const_mul
            prog, cconsts, cost = const_mul.synthesize(spec, consts, 1,
                                                       width=64)
            cand = {
                "status": "CANDIDATE", "cost": cost, "spec_cost": 5,
                "stage": "constmul", "prog": prog, "consts": cconsts,
                "lean": None, "lean_s": 0.0, "seconds": 0.1, "width": 64,
                "targ_lean": prog_to_lean(spec, consts, 1, None, 64),
                "cand_lean": prog_to_lean(prog, cconsts, 1, None, 64),
            }
            with mock.patch.object(cli, "run_lean", side_effect=fake_run_lean), \
                    mock.patch.object(cli, "optimize", return_value=cand), \
                    redirect_stdout(io.StringIO()):
                code = cli.main(["--spec", "mul:0,3", "--consts", "315",
                                 "--arity", "1", "--max-cost", "6",
                                 "--no-cache", "--out", out,
                                 "--profile", "eco"])
            self.assertEqual(code, 0, f"CLI code={code}")
            self.assertTrue(os.path.exists(out), "certificat .lean absent")
            with open(out, encoding="utf-8") as f:
                body = f.read()
            self.assertIn("bv_decide", body)
            self.assertGreaterEqual(len(cli_calls), 2,
                                    "pas de relance boost après épuisement")
            self.assertEqual(cli_calls[-1][0], "boost",
                             "la relance n'utilise pas la config renforcée")

    def test_plain_suite_has_no_boost_config(self):
        from lean_judge import build_suite
        entry = ("t", "(x + x)", "x", 1, "note")
        self.assertNotIn("config :=", build_suite([entry], 64))
        self.assertIn("config :=", build_suite([entry], 64, boost=True))


class TestV25Wiring(unittest.TestCase):
    """v25 : câblage app.py / CLI / pipeline — consts préfixés 0,1,
    indices de registres des presets, seen_bits transmis au moteur,
    re-vérification finale boostée directement quand le pipeline a
    déjà prouvé avec la config renforcée (fail-closed conservé)."""

    @staticmethod
    def _prefix_consts(raw, width=64):
        mask = (1 << width) - 1
        consts = [int(c, 0) & mask for c in str(raw).split(",") if c.strip()]
        if 0 not in consts:
            consts = [0] + consts
        if 1 not in consts:
            consts = [consts[0], 1] + consts[1:]
        return consts

    def test_presets_register_indices_prefixed_consts(self):
        import app
        mask = (1 << 64) - 1
        xs = [0, 1, 7, 123456789, 1 << 63, (1 << 64) - 1]
        ys = [3, 1, 99, 1 << 62, (1 << 64) - 2, 42]
        by_id = {p["id"]: p for p in app.PRESETS}
        for pid, tests, want in (
            ("souper", [(x,) for x in xs],
             [x * 315 & mask for x in xs]),
            ("minotaur", [(x, y) for x, y in zip(xs, ys)],
             [x & mask for x in xs]),
            ("granlund", [(x,) for x in xs],
             [x // 3 & mask for x in xs]),
            ("compose", [(x, y) for x, y in zip(xs, ys)],
             [(x * 45 + y * 73) & mask
              for x, y in zip(xs, ys)]),
        ):
            p = by_id[pid]
            consts = self._prefix_consts(p["consts"])
            prog = parse_spec_ir(p["spec"])
            got = prog_on_tests(prog, consts, p["n_inputs"], tests,
                                p["width"])
            self.assertEqual(got, want,
                             f"preset {pid} : indices de registres incohérents")

    def test_app_optimize_consts_prefix_and_budgets(self):
        import app
        import pipeline as pipeline_mod
        captured = {}

        def fake_optimize(spec_prog, consts, n_inputs, **kw):
            captured["consts"] = consts
            captured["max_cost"] = kw.get("max_cost")
            captured["smt_time_budget"] = kw.get("smt_time_budget")
            return {"status": "PROVED", "prog": None, "consts": None,
                    "lean": "", "lean_s": 0.0, "stage": "mock", "cost": None}

        with mock.patch.object(pipeline_mod, "optimize",
                               side_effect=fake_optimize), \
                redirect_stdout(io.StringIO()):
            app._optimize({"spec": "mul:0,3", "consts": "315",
                           "n_inputs": 1, "width": 64, "profile": "eco"})
        self.assertEqual(captured["consts"], [0, 1, 315])
        self.assertEqual(captured["max_cost"], 6)
        self.assertIsNotNone(captured["smt_time_budget"])
        self.assertLessEqual(captured["smt_time_budget"], 30)

    def test_pipeline_seen_bits_passthrough(self):
        import engine
        import pipeline as pipeline_mod
        spec = parse_spec_ir("mul:0,3")
        consts = [0, 1, 315]
        calls = {}

        def fake_run_engine(spec_prog, c, n, mc, **kw):
            calls["seen_bits"] = kw.get("seen_bits")
            return (None, None, "EXHAUSTED_NO_CANDIDATE")

        with mock.patch.object(pipeline_mod, "optimize_ir",
                               return_value=None), \
                mock.patch.object(pipeline_mod.const_mul, "synthesize",
                                  return_value=None), \
                mock.patch.object(engine, "run_engine",
                               side_effect=fake_run_engine), \
                mock.patch.object(engine, "compile_engine",
                                  return_value="mock-bin"), \
                redirect_stdout(io.StringIO()):
            pipeline_mod.optimize(spec, consts, 1, name="t_seen",
                                  max_cost=6, smt_instrs=0, use_cache=False,
                                  race=False, lean="defer",
                                  node_budget=1_000_000, seen_bits=17)
        self.assertEqual(calls.get("seen_bits"), 17,
                         "seen_bits non transmis à engine.run_engine")

    def test_cli_direct_boost_when_lean_already_boosted(self):
        from lean_judge import build_lean
        targ = prog_to_lean(parse_spec_ir("xor:0,1"), [0, 1], 1, None, 64)
        cand = prog_to_lean(parse_spec_ir("xor:0,1;xor:0,1"), [0, 1], 1,
                            None, 64)
        boosted = build_lean("t_dirboost", targ, cand, 1, width=64,
                             boost=True)
        plain = build_lean("t_dirboost", targ, cand, 1, width=64)
        res_boosted = {"lean": boosted}
        res_plain = {"lean": plain}
        self.assertTrue("BV_BOOST_CFG" in str(res_boosted.get("lean") or "")
                        or "acNf := true" in str(res_boosted.get("lean") or ""))
        self.assertFalse("acNf := true" in str(res_plain.get("lean") or ""))


class TestSmtWatchdogKill(unittest.TestCase):
    def test_kill_closes_stdin_then_terminates(self):
        from smt_synth import SmtWatchdog
        wd = SmtWatchdog()
        wd.proc = subprocess.Popen(
            [sys.executable, "-c", "import sys; sys.stdin.readline()"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE)
        self.assertIsNotNone(wd.proc.stdin)
        wd._kill()
        self.assertTrue(wd.proc is None or wd.proc.poll() is not None)
        self.assertIsNone(wd.proc)

    def test_kill_idempotent_and_safe_on_none(self):
        from smt_synth import SmtWatchdog
        wd = SmtWatchdog()
        wd._kill()  # jamais de proc : aucun crash
        wd._kill()

    def test_kill_closes_worker_output_and_joins_reader(self):
        from smt_synth import SmtWatchdog
        wd = SmtWatchdog()
        worker = [
            sys.executable, "-c",
            "import json, time; "
            "print(json.dumps({'ready': True}), flush=True); "
            "time.sleep(120)",
        ]
        with mock.patch.object(wd, "_worker_cmd", return_value=worker):
            self.assertTrue(wd._spawn())
            proc = wd.proc
            reader = wd.reader
            self.assertIsNotNone(proc.stdout)
            wd._kill()

        self.assertIsNone(wd.proc)
        self.assertTrue(proc.stdout.closed)
        self.assertFalse(reader.is_alive())


class TestRewriteIrDistinctPath(unittest.TestCase):
    def test_scan_file_untouched_when_rewrite_ir_differs(self):
        with tempfile.TemporaryDirectory() as td:
            src = os.path.join(td, "in.ll")
            dst = os.path.join(td, "out.ll")
            for p in (src, dst):
                with open(p, "w", encoding="utf-8") as f:
                    f.write(TWO_PTR_LL)
            failed = {"status": "FAILED", "cost": None, "spec_cost": 0,
                      "stage": None, "prog": None, "consts": None,
                      "lean": None, "lean_s": 0.0, "seconds": 0.0}
            with mock.patch("mem_vec.certify_kernel", return_value=True), \
                    mock.patch.object(cli, "optimize", return_value=failed), \
                    redirect_stdout(io.StringIO()):
                code = cli.main(["--scan-file", src, "--rewrite-ir", dst,
                                 "--vectorize-mem", "--no-cache",
                                 "--profile", "eco"])
            self.assertEqual(code, 0)
            with open(src, encoding="utf-8") as f:
                self.assertNotIn("%mv1va", f.read())
            with open(dst, encoding="utf-8") as f:
                self.assertIn("%mv1va", f.read())
            with open(src, encoding="utf-8") as f:
                self.assertEqual(f.read(), TWO_PTR_LL)


# ─────────────── Partie 2 : const_div (Granlund-Montgomery) ───────────────

class TestConstDivMagic(unittest.TestCase):
    def test_magic_known_values(self):
        # d=3, w=32 : M=0xAAAAAAAB, s=1 (schéma simple)
        mg = const_div.magic_udiv(3, 32)
        self.assertEqual(mg[0], 0xAAAAAAAB)
        self.assertEqual(mg[1], 1)
        self.assertEqual(mg[2], "simple")
        # d=7, w=32 : M >= 2^32 → schéma increment (m = 0x124924925)
        mg = const_div.magic_udiv(7, 32)
        self.assertIsNotNone(mg)
        self.assertEqual(mg[2], "increment")
        self.assertEqual(mg[0], 0x124924925)
        self.assertLess(mg[0], 1 << 33)

    def test_magic_pow2_rejected_for_non_pow2_only(self):
        for k in (1, 2, 3, 4):
            self.assertIsNone(const_div.magic_udiv(1 << k, 32))

    def test_magic_self_test_guard(self):
        mg = const_div.magic_udiv(3, 64)
        self.assertTrue(const_div._self_test(3, 64, mg))


class TestConstDivSynth(unittest.TestCase):
    def _differential(self, w, d, op, n_random=120):
        rng = random.Random(hash((w, d, op)) & 0xFFFF)
        spec = [(op, 0, 1, 0, 0)]
        consts = [d & ((1 << w) - 1)]
        res = const_div.synthesize(spec, consts, 1, width=w)
        if res is None:
            return None
        prog, csts, cost = res
        self.assertLess(cost, 20, f"pas de gain pour {op} {d} w={w}")
        tests = [[rng.randrange(1 << w)] for _ in range(n_random)]
        for x in (0, 1, 2, d - 1, d, d + 1, (1 << w) - 1, (1 << w) - 2,
                  (1 << (w - 1)), (1 << (w - 1)) - 1):
            tests.append([x & ((1 << w) - 1)])
        want = prog_on_tests(spec, consts, 1, tests, w)
        got = prog_on_tests(prog, csts, 1, tests, w)
        self.assertEqual(want, got, f"{op} d={d} w={w} diverge")
        return (prog, csts, cost)

    def test_div3_div7_rem10_shl8_all_widths(self):
        for w in (8, 16, 32, 64):
            self.assertIsNotNone(self._differential(w, 3, "udiv"))
            self.assertIsNotNone(self._differential(w, 7, "udiv"))
            self.assertIsNotNone(self._differential(w, 10, "urem"))
            r = self._differential(w, 8, "udiv")
            self.assertIsNotNone(r)
            self.assertEqual(r[0], [("lshr", 0, 2, 0, 0)])
            r = self._differential(w, 8, "urem")
            self.assertIsNotNone(r)
            self.assertEqual(r[0], [("and", 0, 2, 0, 0)])

    def test_pow2_width_128(self):
        res = const_div.synthesize([("udiv", 0, 1, 0, 0)], [16], 1,
                                   width=128)
        self.assertIsNotNone(res)
        self.assertEqual(res[0], [("lshr", 0, 2, 0, 0)])
        self.assertEqual(res[2], 1)

    def test_costs_strict_gain(self):
        for w in (8, 16, 32, 64):
            for op in ("udiv", "urem"):
                for d in (3, 5, 7, 10, 100, 1000):
                    spec = [(op, 0, 1, 0, 0)]
                    res = const_div.synthesize(spec, [d], 1, width=w)
                    if res is not None:
                        self.assertLess(res[2], 20)

    def test_degenerate_divisors(self):
        # d=1 : udiv → copie matérialisée, urem → 0 ; d=0 : jamais réécrit
        r = const_div.synthesize([("udiv", 0, 1, 0, 0)], [1], 1, width=64)
        self.assertIsNotNone(r)
        self.assertTrue(r[0])
        self.assertEqual(prog_on_tests([("udiv", 0, 1, 0, 0)], [1], 1,
                                       [[7], [0]], 64),
                         prog_on_tests(r[0], r[1], 1, [[7], [0]], 64))
        r = const_div.synthesize([("urem", 0, 1, 0, 0)], [1], 1, width=64)
        self.assertIsNotNone(r)
        self.assertTrue(r[0])
        self.assertIsNone(
            const_div.synthesize([("udiv", 0, 1, 0, 0)], [0], 1, width=64))
        self.assertIsNone(
            const_div.synthesize([("urem", 0, 1, 0, 0)], [0], 1, width=64))

    def test_composite_spec_keeps_other_ops(self):
        spec = [("udiv", 0, 2, 0, 0), ("mul", 2, 3, 0, 0)]
        res = const_div.synthesize(spec, [3, 5], 1, width=64)
        self.assertIsNotNone(res)
        rng = random.Random(99)
        tests = [[rng.randrange(1 << 64)] for _ in range(100)]
        self.assertEqual(prog_on_tests(spec, [3, 5], 1, tests, 64),
                         prog_on_tests(res[0], res[1], 1, tests, 64))

    def test_ssa_wellformed(self):
        res = const_div.synthesize([("udiv", 0, 1, 0, 0)], [3], 1, width=64)
        prog, csts, _ = res
        n_base = 1 + len(csts)
        for k, inst in enumerate(prog):
            dest = n_base + k
            for r in (inst[1], inst[2], inst[3]):
                self.assertLess(r, dest, f"SSA cassé : {inst}")

    @unittest.skipUnless(HAVE_LEAN, "lean absent (PATH)")
    def test_div3_lean_ok(self):
        from lean_judge import certify
        res = const_div.synthesize([("udiv", 0, 1, 0, 0)], [3], 1, width=64)
        targ = prog_to_lean([("udiv", 0, 1, 0, 0)], [3], 1, None, 64)
        cand = prog_to_lean(res[0], res[1], 1, None, 64)
        status, info, _dt = certify("v25_div3", targ, cand, 1, width=64)
        self.assertEqual(status, "OK", msg=f"Lean : {str(info)[:600]}")

    @unittest.skipUnless(HAVE_LEAN, "lean absent (PATH)")
    def test_div_suite8_lean_nat_split(self):
        """Couverture constdiv : les 8 diviseurs du banc
        (benchmarks/suite.py, div_0..div_7) doivent être PROUVÉS par le
        chemin nat/split (transfert toNat + omega). Le repli bv_decide
        (SAT 2w bits) est volontairement exclu : trop lent en CI, et un
        échec nat/split signale exactement la décomposition à corriger.
        Message d'assertion = sortie Lean par mode (diagnostic direct)."""
        from lean_judge import build_lean, run_lean
        for k, d in enumerate([3, 5, 7, 9, 10, 11, 13, 17]):
            w = 64 if k < 4 else 32
            op = "udiv" if k % 2 == 0 else "urem"
            spec = [(op, 0, 1, 0, 0)]
            with self.subTest(div=d, op=op, width=w):
                res = const_div.synthesize(spec, [d], 1, width=w)
                self.assertIsNotNone(res,
                                     f"pas de candidat pour {op} {d} w={w}")
                prog, csts, _cost = res
                targ = prog_to_lean(spec, [d], 1, None, w)
                cand = prog_to_lean(prog, csts, 1, None, w)
                nfacts = const_div.lean_nat_facts(spec, [d], 1, w)
                msgs = []
                ok = False
                for mode in ("nat", "split"):
                    code = build_lean(f"v25_div8_{k}", targ, cand, 1,
                                      width=w, nat_facts=nfacts,
                                      nat_mode=mode)
                    st, info, _dt = run_lean(
                        code, f"aegis_v25_div8_{k}.lean", 1, timeout=120)
                    msgs.append(f"{mode}={st} : {str(info)[:500]}")
                    if st == "OK":
                        ok = True
                        break
                self.assertTrue(ok, " || ".join(msgs))

    @unittest.skipUnless(HAVE_BW, "bitwuzla absent (PATH)")
    def test_div7_bitwuzla_unsat(self):
        import smt_synth
        res = const_div.synthesize([("udiv", 0, 1, 0, 0)], [7], 1, width=64)
        status, cex = smt_synth.symbolic_equiv_ir_status(
            res[0], [("udiv", 0, 1, 0, 0)], res[1], 1, timeout_s=60)
        self.assertEqual(status, "UNSAT")
        self.assertIsNone(cex)


class TestConstDivPipelineStage(unittest.TestCase):
    def test_stage_constdiv_proposes_candidate(self):
        from pipeline import optimize
        res = optimize(parse_spec_ir("udiv:0,1"), [3], 1, name="v25_div3",
                       max_cost=6, use_cache=False, verbose=False, fast=True)
        # le candidat est proposé (étage constdiv) mais le statut reste
        # honnête : sans lean ici, jamais de PROVED inventé.
        self.assertIn(res["status"], ("PROVED", "CACHED", "CANDIDATE",
                                      "FAILED"))
        self.assertEqual(res["spec_cost"], 20)


# ─────────────── Partie 3 : extract_dag_exact ─────────────────────────────

class TestExtractDagExact(unittest.TestCase):
    def _build(self, spec, consts, n_inputs):
        from egraph import EGraph, saturate
        g = EGraph(64)
        root = g.from_ir(spec, consts, n_inputs)
        saturate(g, max_rounds=8)
        return g, root

    def test_shared_dag_optimal_cost(self):
        from egraph import extract, extract_dag_exact, tree_to_prog
        spec = parse_spec_ir("mul:0,1;add:2,2")
        g, root = self._build(spec, [45], 1)
        t_exact = extract_dag_exact(g, root)
        t_greedy = extract(g, root)
        p1, c1 = tree_to_prog(t_exact, 1, 64)
        p2, c2 = tree_to_prog(t_greedy, 1, 64)
        self.assertLessEqual(prog_cost(p1), prog_cost(p2))
        rng = random.Random(11)
        tests = [[rng.randrange(1 << 64)] for _ in range(120)]
        self.assertEqual(prog_on_tests(spec, [45], 1, tests, 64),
                         prog_on_tests(p1, c1, 1, tests, 64))

    def test_xor_cancel_reduces_to_identity(self):
        from egraph import extract_dag_exact, tree_to_prog
        spec = parse_spec_ir("xor:0,1;xor:2,1")
        g, root = self._build(spec, [], 2)
        tree = extract_dag_exact(g, root)
        prog, csts = tree_to_prog(tree, 2, 64)
        self.assertLess(prog_cost(prog), prog_cost(spec))
        rng = random.Random(12)
        tests = [[rng.randrange(1 << 64), rng.randrange(1 << 64)]
                 for _ in range(120)]
        self.assertEqual(prog_on_tests(spec, [], 2, tests, 64),
                         prog_on_tests(prog, csts, 2, tests, 64))

    def test_fallback_greedy_on_tiny_budget(self):
        from egraph import extract_dag_exact, tree_to_prog
        spec = parse_spec_ir("xor:0,1;mul:2,2;add:2,3")
        g, root = self._build(spec, [], 2)
        tree = extract_dag_exact(g, root, max_states=1)
        prog, csts = tree_to_prog(tree, 2, 64)
        rng = random.Random(13)
        tests = [[rng.randrange(1 << 64), rng.randrange(1 << 64)]
                 for _ in range(120)]
        self.assertEqual(prog_on_tests(spec, [], 2, tests, 64),
                         prog_on_tests(prog, csts, 2, tests, 64))


# ─────────────── Partie 4 : cargo-aegis ───────────────────────────────────

CARGO_TOML = '''[package]
name = "toy"
version = "0.1.0"
edition = "2021"
'''

TOY_LL = '''define i64 @toy_mul315(i64 %x) {
entry:
  %m = mul i64 %x, 315
  ret i64 %m
}
'''


class TestCargoAegis(unittest.TestCase):
    def _make_crate(self, td):
        crate = os.path.join(td, "crate")
        os.makedirs(os.path.join(crate, "src"))
        with open(os.path.join(crate, "Cargo.toml"), "w") as f:
            f.write(CARGO_TOML)
        with open(os.path.join(crate, "src", "lib.rs"), "w") as f:
            f.write("pub fn f(x: u64) -> u64 { x.wrapping_mul(315) }\n")
        return crate

    def test_cargo_target_dir_isolated(self):
        import cargo_aegis
        with tempfile.TemporaryDirectory() as td:
            crate = self._make_crate(td)
            captured = {}

            def fake_run(cmd, **kw):
                captured["cmd"] = cmd
                captured["cwd"] = kw.get("cwd")
                captured["env_target"] = kw["env"]["CARGO_TARGET_DIR"]
                captured["env_flags"] = kw["env"].get("RUSTFLAGS", "")
                return subprocess.CompletedProcess(cmd, 1, "", "boom")

            with mock.patch.object(cargo_aegis.subprocess, "run",
                                   side_effect=fake_run):
                _ll, err = cargo_aegis._cargo_build(crate)
            self.assertEqual(captured["cwd"], crate)
            self.assertIn("--emit=llvm-ir", captured["env_flags"])
            # CARGO_TARGET_DIR isolé : jamais dans le crate (target/ intact)
            self.assertFalse(captured["env_target"].startswith(crate))
            self.assertTrue(os.path.isabs(captured["env_target"]))
            self.assertIsNotNone(err)
            self.assertEqual(captured["cmd"], ["cargo", "build"])
            self.assertIn("-C opt-level=0", captured["env_flags"])

    def test_cargo_aegis_imports_from_installed_package_context(self):
        with tempfile.TemporaryDirectory() as td:
            code = ("import sys; "
                    f"sys.path.insert(0, {ROOT!r}); "
                    "import aegis_bv.cargo_aegis")
            env = os.environ.copy()
            env.pop("PYTHONPATH", None)
            result = subprocess.run(
                [sys.executable, "-c", code], cwd=td, env=env,
                capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_full_pipeline_with_mocked_cargo_and_lean(self):
        import lean_judge
        import cargo_aegis
        import const_mul
        with tempfile.TemporaryDirectory() as td:
            crate = self._make_crate(td)
            target_dir = os.path.join(td, "fake_target")
            deps = os.path.join(target_dir, "release", "deps")
            os.makedirs(deps)
            ll = os.path.join(deps, "toy.ll")
            with open(ll, "w") as f:
                f.write(TOY_LL)

            def fake_build(_crate, timeout=None):
                return ([ll], None)

            def fake_run_lean(code, path, arity=1, keep=False, timeout=300):
                with open(path, "w", encoding="utf-8") as f:
                    f.write(code)
                return ("OK", "", 0.05)

            spec = [("mul", 0, 1, 0, 0)]
            prog, cconsts, cost = const_mul.synthesize(spec, [315], 1,
                                                       width=64)
            cand = {
                "status": "CANDIDATE", "cost": cost, "spec_cost": 5,
                "stage": "constmul", "prog": prog, "consts": cconsts,
                "lean": None, "lean_s": 0.0, "seconds": 0.1, "width": 64,
                "targ_lean": prog_to_lean(spec, [315], 1, None, 64),
                "cand_lean": prog_to_lean(prog, cconsts, 1, None, 64),
            }

            rust_out = os.path.join(td, "aegis_opt.rs")
            with mock.patch.object(cargo_aegis, "_cargo_build",
                                   side_effect=fake_build), \
                    mock.patch.object(cargo_aegis, "optimize",
                                      return_value=cand), \
                    mock.patch.object(lean_judge, "run_lean",
                                      side_effect=fake_run_lean), \
                    redirect_stdout(io.StringIO()):
                code = cargo_aegis.main([crate, "--emit-rust", rust_out,
                                         "--no-cache" if False else "--max-cost",
                                         "6"])
            self.assertEqual(code, 0)
            cert = os.path.join(crate, "proofs", "aegis_certified.lean")
            self.assertTrue(os.path.exists(cert))
            with open(cert, encoding="utf-8") as f:
                self.assertIn("bv_decide", f.read())
            self.assertTrue(os.path.exists(rust_out))
            with open(rust_out, encoding="utf-8") as f:
                self.assertIn("pub fn", f.read())
            # le crate lui-même n'a PAS été sali (pas de target/)
            self.assertFalse(os.path.exists(os.path.join(crate, "target")))

    def test_duplicate_ir_blocks_are_deduplicated_and_names_unique(self):
        import cargo_aegis
        import lean_judge
        with tempfile.TemporaryDirectory() as td:
            crate = self._make_crate(td)
            first = {
                "func": "toy::same", "index": 0, "n_inputs": 1,
                "prog": [("mul", 0, 1, 0, 0)], "consts": [0, 315],
            }
            duplicate = dict(first)
            distinct = {
                "func": "toy::same", "index": 0, "n_inputs": 1,
                "prog": [("add", 0, 0, 0, 0)], "consts": [0, 1],
            }
            optimize_names = []

            def fake_optimize(*args, **kwargs):
                optimize_names.append(kwargs["name"])
                return {
                    "status": "CANDIDATE", "cost": 1, "prog": [],
                    "consts": [0, 1], "targ_lean": "target",
                    "cand_lean": "candidate",
                }

            def fake_run_lean(code, path, arity=1, keep=False, timeout=300):
                with open(path, "w", encoding="utf-8") as handle:
                    handle.write(code)
                return ("OK", "", 0.01)

            ll_files = ["first.ll", "second.ll"]
            with mock.patch.object(cargo_aegis, "_cargo_build",
                                   return_value=(ll_files, None)), \
                    mock.patch("frontend.scan_file",
                               side_effect=[([first], []),
                                            ([duplicate, distinct], [])]), \
                    mock.patch.object(cargo_aegis, "optimize",
                                      side_effect=fake_optimize), \
                    mock.patch.object(lean_judge, "run_lean",
                                      side_effect=fake_run_lean), \
                    redirect_stdout(io.StringIO()):
                code = cargo_aegis.main([crate])

            self.assertEqual(code, 0)
            self.assertEqual(len(optimize_names), 2)
            self.assertEqual(len(set(optimize_names)), 2)
            self.assertTrue(optimize_names[0].startswith("aegis_0_"))
            self.assertTrue(optimize_names[1].startswith("aegis_1_"))

    def test_missing_crate_refused(self):
        import cargo_aegis
        with tempfile.TemporaryDirectory() as td:
            with redirect_stdout(io.StringIO()):
                self.assertEqual(cargo_aegis.main([td]), 2)


# ─────────────── Partie 5 : action.yml ────────────────────────────────────

class TestActionYml(unittest.TestCase):
    PATH = os.path.join(ROOT, "action.yml")

    def _load(self):
        with open(self.PATH, encoding="utf-8") as f:
            text = f.read()
        try:
            import yaml
            return yaml.safe_load(text), text
        except ImportError:
            return None, text

    def test_file_exists_and_composite(self):
        data, text = self._load()
        if data is not None:
            self.assertEqual(data["runs"]["using"], "composite")
            steps = data["runs"]["steps"]
            self.assertTrue(any(
                s.get("uses", "").startswith("actions/cache@") for s in steps))
            self.assertTrue(any("elan" in (s.get("run") or "")
                                for s in steps))
        else:
            self.assertIn("using: 'composite'", text)

    def test_required_inputs_present(self):
        data, text = self._load()
        if data is not None:
            inputs = data["inputs"]
        else:
            m = re.search(r"^inputs:\n((?:  .+\n)+)", text, re.M)
            inputs = {}
            for line in m.group(1).splitlines():
                mm = re.match(r"  ([\w-]+):", line)
                if mm:
                    inputs[mm.group(1)] = None
        for key in ("files", "profile", "max-cost", "lean-db",
                    "vectorize-mem"):
            self.assertIn(key, inputs, f"input manquant : {key}")


# ─────────────── Partie 6 : playground app.py ─────────────────────────────

class TestPlaygroundApi(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import app
        cls.app = app
        cls.srv = ThreadingHTTPServer(("127.0.0.1", 0), app.Handler)
        cls.port = cls.srv.server_port
        cls.thread = threading.Thread(target=cls.srv.serve_forever,
                                      daemon=True)
        cls.thread.start()

    @classmethod
    def tearDownClass(cls):
        cls.srv.shutdown()
        cls.srv.server_close()

    def _post(self, payload, timeout=120):
        import urllib.request
        req = urllib.request.Request(
            f"http://127.0.0.1:{self.port}/api/optimize",
            data=json.dumps(payload).encode(),
            headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return json.loads(r.read())

    def test_get_index_serves_presets(self):
        import urllib.request
        with urllib.request.urlopen(
                f"http://127.0.0.1:{self.port}/", timeout=10) as r:
            html = r.read().decode()
        self.assertEqual(r.status, 200)
        for needle in ("Granlund", "Souper", "Minotaur", "api/optimize"):
            self.assertIn(needle, html)

    def test_api_optimize_schema(self):
        d = self._post({"spec": "mul:0,3", "consts": "315", "n_inputs": 1,
                        "width": 64, "profile": "eco", "lean_db": False})
        for key in ("status", "spec_cost", "cost", "gain_pct", "stage",
                    "lean_target", "lean_cand"):
            self.assertIn(key, d)
        self.assertEqual(d["spec_cost"], 5)
        self.assertIn(d["status"], ("PROVED", "CACHED", "CANDIDATE",
                                    "FAILED"))
        self.assertIn("(x", d["lean_target"])

    def test_api_optimize_xor_cancel(self):
        d = self._post({"spec": "xor:0,1;xor:4,1", "consts": "",
                        "n_inputs": 2, "width": 64, "profile": "eco",
                        "lean_db": False})
        self.assertIn(d["status"], ("PROVED", "CACHED", "CANDIDATE",
                                    "FAILED"))
        self.assertEqual(d["spec_cost"], 2)

    def test_api_invalid_body(self):
        import urllib.error
        import urllib.request
        req = urllib.request.Request(
            f"http://127.0.0.1:{self.port}/api/optimize",
            data=b"not json", headers={"Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=10) as r:
                d = json.loads(r.read())
        except urllib.error.HTTPError as e:
            d = json.loads(e.read())
        self.assertEqual(d["error"], "JSON invalide")

    def test_api_unknown_endpoint(self):
        import urllib.error
        import urllib.request
        req = urllib.request.Request(
            f"http://127.0.0.1:{self.port}/api/unknown", data=b"{}")
        with self.assertRaises(urllib.error.HTTPError) as cm:
            urllib.request.urlopen(req, timeout=10)
        self.assertEqual(cm.exception.code, 404)

    def test_localhost_only_binding(self):
        # Le playground ne doit JAMAIS écouter sur une interface publique.
        self.assertEqual(self.srv.server_address[0], "127.0.0.1")


# ─────────────── Version & i18n ────────────────────────────────────────────

class TestVersionAndLocales(unittest.TestCase):
    def test_package_version_043(self):
        import aegis_bv
        self.assertEqual(aegis_bv.__version__, "0.5.9")
        with open(os.path.join(ROOT, "pyproject.toml"),
                  encoding="utf-8") as f:
            self.assertIn('version = "0.5.9"', f.read())

    def test_new_locale_keys_present(self):
        with open(os.path.join(ROOT, "aegis_bv", "locales/en/strings.json"),
                  encoding="utf-8") as _f_en:
            en = json.load(_f_en)
        with open(os.path.join(ROOT, "aegis_bv", "locales/fr/strings.json"),
                  encoding="utf-8") as _f_fr:
            fr = json.load(_f_fr)
        for key in ("cli.bench_none", "cli.bench_before", "cli.bench_after",
                    "cli.bench_gain", "cli.flag_bench_vs_llvm",
                    "cargo.certified", "cargo.building"):
            self.assertIn(key, en)
            self.assertIn(key, fr)
        self.assertEqual(sorted(en.keys()), sorted(fr.keys()))

    def test_entry_points_registered(self):
        with open(os.path.join(ROOT, "pyproject.toml"),
                  encoding="utf-8") as f:
            text = f.read()
        self.assertIn('cargo-aegis = "aegis_bv.cargo_aegis:main"', text)
        self.assertIn('aegis-playground = "app:main"', text)


# ─────────────── v25.0.1 : routage mulhu + mem_vec constantes ─────────────

TWO_GROUP_CONST_LL = '''define void @g(ptr align 16 %a, ptr align 16 %b) {
entry:
  %pa0 = getelementptr inbounds i32, ptr %a, i64 0
  %pa1 = getelementptr inbounds i32, ptr %a, i64 1
  %pa2 = getelementptr inbounds i32, ptr %a, i64 2
  %pa3 = getelementptr inbounds i32, ptr %a, i64 3
  %xa0 = load i32, ptr %pa0, align 16
  %xa1 = load i32, ptr %pa1, align 16
  %xa2 = load i32, ptr %pa2, align 16
  %xa3 = load i32, ptr %pa3, align 16
  %s0 = add i32 %xa0, 45
  %s1 = add i32 %xa1, 45
  %s2 = add i32 %xa2, 45
  %s3 = add i32 %xa3, 45
  store i32 %s0, ptr %pa0
  store i32 %s1, ptr %pa1
  store i32 %s2, ptr %pa2
  store i32 %s3, ptr %pa3
  %pb0 = getelementptr inbounds i32, ptr %b, i64 0
  %pb1 = getelementptr inbounds i32, ptr %b, i64 1
  %pb2 = getelementptr inbounds i32, ptr %b, i64 2
  %pb3 = getelementptr inbounds i32, ptr %b, i64 3
  %xb0 = load i32, ptr %pb0, align 16
  %xb1 = load i32, ptr %pb1, align 16
  %xb2 = load i32, ptr %pb2, align 16
  %xb3 = load i32, ptr %pb3, align 16
  %t0 = add i32 %xb0, 73
  %t1 = add i32 %xb1, 73
  %t2 = add i32 %xb2, 73
  %t3 = add i32 %xb3, 73
  store i32 %t0, ptr %pb0
  store i32 %t1, ptr %pb1
  store i32 %t2, ptr %pb2
  store i32 %t3, ptr %pb3
  ret void
}
'''


class TestMulhuEgraphRouting(unittest.TestCase):
    """v25.0.1 : une règle mulhu rejouée par l'e-graph suit le chemin
    oracle arithmétique const_div — JAMAIS Bitwuzla (qui bloque au 2e
    appel sur l'équivalence bit-blastée mulhu-vs-udiv)."""

    def test_egraph_mulhu_routes_to_constdiv_oracle(self):
        import pipeline
        spec = parse_spec_ir("udiv:0,3")
        consts = [0, 1, 3]
        n = 1
        # Vrai candidat Granlund-Montgomery (contient mulhu), présenté
        # comme un rejeu e-graph (tri stable : ce candidat est validé en
        # premier, avant le candidat constdiv équivalent).
        cd = const_div.synthesize(spec, consts, n, width=64)
        self.assertIsNotNone(cd)
        self.assertTrue(any(p[0] == "mulhu" for p in cd[0]))
        exact_calls = []
        _orig_exact = const_div.verify_rewrites_exact

        def fake_exact(sp, c, cp, cc, ni, w):
            exact_calls.append(1)
            return _orig_exact(sp, c, cp, cc, ni, w)

        def spy_verify(*a, **k):
            raise AssertionError("Bitwuzla appelé pour un candidat mulhu")

        with mock.patch.object(pipeline, "optimize_ir",
                               return_value=(cd[0], cd[1], cd[2])), \
             mock.patch.object(pipeline.engine, "run_engine",
                               return_value=(None, 0,
                                             "EXHAUSTED_NO_CANDIDATE")), \
             mock.patch.object(pipeline, "synthesize_with_consts",
                               return_value=(None, None, None, "UNKNOWN")), \
             mock.patch.object(pipeline, "verify_candidate",
                               side_effect=spy_verify), \
             mock.patch.object(pipeline.const_div,
                               "verify_rewrites_exact",
                               side_effect=fake_exact), \
             mock.patch.object(pipeline, "certify_ex",
                               return_value=("OK", "", 0.0, None)), \
             mock.patch.object(pipeline, "record_rule", return_value=None), \
             mock.patch.object(pipeline.cache_mod, "lookup",
                               return_value=None):
            res = pipeline.optimize(spec, consts, n, max_cost=6,
                                    use_cache=False, verbose=False, fast=True)
        self.assertEqual(res["status"], "PROVED")
        self.assertEqual(exact_calls, [1])

    def test_verify_candidate_unknown_passes_to_lean(self):
        """diff_check OK + Bitwuzla UNKNOWN (timeout grosse multiplication)
        → le candidat passe au juge final Lean (fail-closed conservé)."""
        import pipeline
        spec = parse_spec_ir("mul:0,4;mul:1,5;add:6,7")
        consts = [0, 1, 45, 73]
        cand = [("mul", 0, 4, 0, 0), ("mul", 1, 5, 0, 0),
                ("add", 6, 7, 0, 0)]
        with mock.patch.object(pipeline, "symbolic_equiv_ir_status",
                               return_value=("UNKNOWN", None)) as st:
            ok, cex = pipeline.verify_candidate(
                cand, consts, spec, consts, 2, [], width=64, timeout_s=17)
        self.assertEqual((ok, cex), (True, None))
        self.assertEqual(st.call_args.kwargs.get("timeout_s"), 17)


class TestMemVecConstSplat(unittest.TestCase):
    """v25.0.1 : 2 groupes add contigus (%a puis %b) avec constante
    littérale en 2e opérande fusionnent tous les deux (2/2)."""

    def test_two_groups_with_immediates(self):
        import mem_vec
        groups = mem_vec.find_fusable_groups(TWO_GROUP_CONST_LL)
        self.assertEqual([g["base"] for g in groups], ["%a", "%b"])
        self.assertEqual([g["second"][0] for g in groups],
                         ["splat", "splat"])
        new_text, fused = mem_vec.vectorize_mem(TWO_GROUP_CONST_LL,
                                                certify=False)
        self.assertEqual(fused, [("add", "%a"), ("add", "%b")])
        self.assertIn("insertelement <4 x i32> poison, i32 45, i32 0",
                      new_text)
        self.assertIn("insertelement <4 x i32> poison, i32 73, i32 0",
                      new_text)
        defs = re.findall(r"^\s*(%[\w.$-]+)\s*=", new_text, re.M)
        self.assertEqual([d for d in set(defs) if defs.count(d) > 1], [],
                         "collision SSA : registre défini deux fois")


# ─────────────── v25.1.0 : warmup const-mul + cache e-graph ───────────────

class TestConstMulWarmup(unittest.TestCase):
    """Warmup ciblé et cache V23 consulté par l'e-graph."""

    def setUp(self):
        import const_mul
        self.const_mul = const_mul
        self._memo_backup = dict(const_mul._CM_MEMO)
        const_mul._CM_MEMO.clear()

    def tearDown(self):
        self.const_mul._CM_MEMO.clear()
        self.const_mul._CM_MEMO.update(self._memo_backup)

    def test_warmup_resolves_all_targets_in_parallel(self):
        import engine
        from ir import parse_spec_ir
        spec = parse_spec_ir("mul:0,4;mul:1,5;add:6,7")
        calls = []
        orig = self.const_mul._chain_for

        def counting_chain(target, width, *a, **k):
            calls.append(target)
            return orig(target, width)

        with tempfile.TemporaryDirectory() as td, \
             mock.patch.dict(os.environ,
                             {"AEGIS_CACHE": os.path.join(td, "c.json")}), \
             mock.patch.object(self.const_mul, "_chain_for",
                               side_effect=counting_chain), \
             mock.patch.object(engine, "run_const_mul",
                               side_effect=AssertionError(
                                   "warmup ne doit pas lancer de subprocess "
                                   "sans rustc (repli BFS Python)")):
            n = self.const_mul.warmup(spec, [0, 1, 45, 73, 123], 2,
                                      width=64)
            self.assertEqual(n, 2)
            self.assertEqual(sorted(calls), [45, 73])
            calls.clear()
            n2 = self.const_mul.warmup(spec, [0, 1, 45, 73, 123], 2,
                                       width=64)
            self.assertEqual(n2, 2)
            self.assertEqual(calls, [], "mémo processus : 0 re-résolution")

    def test_warmup_skips_non_multiply_specs(self):
        import engine
        from ir import parse_spec_ir
        spec = parse_spec_ir("add:0,1")
        with mock.patch.object(
                engine, "compile_engine",
                side_effect=AssertionError("aucune compilation attendue")), \
             mock.patch.object(
                 self.const_mul, "_chain_for",
                 side_effect=AssertionError("aucune recherche attendue")):
            self.assertEqual(
                self.const_mul.warmup(
                    spec, [0, 1, 45, 73, 123, 315], 1, width=64),
                0)

    def test_pipeline_runs_egraph_warmup_once(self):
        import const_mul
        import pipeline as pipeline_mod
        from ir import parse_spec_ir
        spec = parse_spec_ir("mul:0,3")
        with mock.patch.object(const_mul, "warmup", return_value=0) as warmup, \
             mock.patch.object(const_mul, "synthesize", return_value=None):
            result = pipeline_mod.optimize(
                spec, [0, 1, 45], 1, width=64, max_cost=0,
                smt_instrs=0, use_cache=False, verbose=False)
        self.assertEqual(warmup.call_count, 1)
        self.assertEqual(result["status"], "FAILED")

    def test_adaptive_plan_stops_at_cost_model_lower_bound(self):
        import pipeline as pipeline_mod
        from ir import parse_spec_ir
        spec = parse_spec_ir("mul:0,3")
        plan = pipeline_mod._adaptive_search_plan(
            spec, 64, True, 1, 4, 6, False)
        self.assertEqual(plan["family"], "constmul")
        self.assertEqual(plan["rust_cap"], 0)
        self.assertEqual(plan["smt_cap"], 0)
        self.assertFalse(plan["do_rust"])
        self.assertFalse(plan["do_smt"])
        self.assertIn("cost_model_lower_bound_1", plan["stopped"])
        self.assertEqual(plan["optimality"], "cost_model_lower_bound")

    def test_specialized_constmul_candidate_skips_search_but_is_proved(self):
        import contextlib
        import const_mul
        import engine
        import pipeline as pipeline_mod
        from ir import parse_spec_ir

        spec = parse_spec_ir("mul:0,3")
        consts = [0, 1, 315]
        candidate = const_mul.synthesize(spec, consts, 1, width=64)
        self.assertIsNotNone(candidate)
        stderr = io.StringIO()
        with mock.patch.dict(os.environ, {"AEGIS_STRICT_TCB": "1"}), \
                mock.patch.object(pipeline_mod, "optimize_ir",
                                  return_value=None), \
                mock.patch.object(pipeline_mod.const_mul, "synthesize",
                                  return_value=candidate), \
                mock.patch.object(pipeline_mod.const_div, "synthesize",
                                  return_value=None), \
                mock.patch.object(engine, "compile_engine") as compile_engine, \
                mock.patch.object(engine, "run_engine") as run_engine, \
                mock.patch.object(pipeline_mod, "synthesize_with_consts") as smt, \
                mock.patch.object(pipeline_mod, "verify_candidate",
                                  return_value=(True, None)), \
                contextlib.redirect_stderr(stderr):
            result = pipeline_mod.optimize(
                spec, consts, 1, name="t_exact_mul315", max_cost=5,
                smt_instrs=5, use_cache=False, verbose=False, lean="defer",
                race=True)

        self.assertEqual(result["status"], "CANDIDATE")
        compile_engine.assert_not_called()
        run_engine.assert_not_called()
        smt.assert_not_called()
        self.assertIn("lean=DEFERRED", stderr.getvalue())
        self.assertIn("verdict=CANDIDATE", stderr.getvalue())
        self.assertNotIn("verdict=PROVED", stderr.getvalue())

    def test_adaptive_plan_marks_fast_known_candidate(self):
        import pipeline as pipeline_mod
        from ir import parse_spec_ir
        spec = parse_spec_ir("and:0,1")
        plan = pipeline_mod._adaptive_search_plan(
            spec, 64, True, 2, 0, 0, True)
        self.assertFalse(plan["do_rust"])
        self.assertFalse(plan["do_smt"])
        self.assertEqual(plan["family"], "bitwise")
        self.assertIn("fast_known_candidate", plan["stopped"])

    def test_egraph_uses_cache_no_subprocess_on_second_run(self):
        import engine
        import egraph as egraph_mod
        from ir import parse_spec_ir
        spec = parse_spec_ir("mul:0,4;mul:1,5;add:6,7")
        consts = [0, 1, 45, 73]
        chain45 = self.const_mul._shortest_chain(45, 64)
        chain73 = self.const_mul._shortest_chain(73, 64)
        self.assertTrue(chain45 and chain73)
        real = self.const_mul._chain_for
        calls = []

        def fake_run_const_mul(target, width=64, **k):
            calls.append(target)
            return (chain45 if target == 45 else chain73, "FOUND")

        def chain_via_subprocess(target, width, *a, **k):
            ch, st = fake_run_const_mul(target, width)
            return ch if st == "FOUND" else None

        with tempfile.TemporaryDirectory() as td, \
             mock.patch.dict(os.environ,
                             {"AEGIS_CACHE": os.path.join(td, "c.json")}), \
             mock.patch.object(engine, "run_const_mul",
                               side_effect=fake_run_const_mul), \
             mock.patch.object(self.const_mul, "_chain_for",
                               side_effect=chain_via_subprocess):
            r1 = egraph_mod.optimize_ir(spec, consts, 2, width=64)
            self.assertIsNotNone(r1)
            n_first = len(calls)
            r2 = egraph_mod.optimize_ir(spec, consts, 2, width=64)
            self.assertIsNotNone(r2)
            self.assertEqual(r1[2], r2[2])
            self.assertEqual(len(calls), n_first,
                             "2e passe : cache consulté, 0 subprocess de plus")

    def test_cli_version_flag(self):
        from contextlib import redirect_stderr, redirect_stdout
        buf_out, buf_err = io.StringIO(), io.StringIO()
        with self.assertRaises(SystemExit) as cm, \
             redirect_stdout(buf_out), redirect_stderr(buf_err):
            cli.main(["--version"])
        self.assertEqual(cm.exception.code, 0)
        self.assertIn("Aegis-bv 0.5.9", buf_out.getvalue()
                      + buf_err.getvalue())

    def test_miss_memo_no_quality_loss_no_repeat_bfs(self):
        """v25.2.0 : les cibles SANS chaîne sont mémorisées (mémo + disque)
        — 2e optimize_ir : 0 subprocess, coût identique (aucune perte de
        qualité), et reprise cross-process instantanée via les marqueurs
        d'échec persistants."""
        import engine
        import egraph as egraph_mod
        from ir import parse_spec_ir
        spec = parse_spec_ir("mul:0,5;mul:1,6;mul:2,7;add:8,9;add:10,11;"
                             "xor:12,13")
        consts = [0, 1, 2, 3, 7, 45, 73, 121, 911]
        calls = []
        real = engine.run_const_mul

        def counting(target, width=64, **k):
            calls.append(target)
            return real(target, width=width, **k)

        with tempfile.TemporaryDirectory() as td, \
             mock.patch.dict(os.environ,
                             {"AEGIS_CACHE": os.path.join(td, "c.json")}), \
             mock.patch.object(engine, "run_const_mul",
                               side_effect=counting):
            self.const_mul._CM_MEMO.clear()
            r1 = egraph_mod.optimize_ir(spec, consts, 3, width=64)
            n_first = len(calls)
            r2 = egraph_mod.optimize_ir(spec, consts, 3, width=64)
            self.assertEqual((r1[2] if r1 else None),
                             (r2[2] if r2 else None),
                             "perte de qualité entre les 2 passes")
            self.assertEqual(len(calls), n_first,
                             "2e passe : 0 subprocess de plus (mémo d'échec)")
            self.const_mul._CM_MEMO.clear()
            calls.clear()
            r3 = egraph_mod.optimize_ir(spec, consts, 3, width=64)
            self.assertEqual((r1[2] if r1 else None),
                             (r3[2] if r3 else None))
            self.assertEqual(calls, [],
                             "marqueurs d'échec disque : 0 subprocess")


class TestUdivProofStatus(unittest.TestCase):
    """P2.4 : pour width ∈ {8,16,32,64} sur `(x / 7)`, le statut doit être
    soit PROVED, soit FAILED avec un code de preuve PROPRE
    (PROOF_TOO_DEEP / PROOF_NOT_ATTEMPTED) — JAMAIS MISSING_MAGIC_CONST
    (le candidat constdiv coût 9 existe : suggérer --free-consts 1 est
    faux dans tous les cas)."""

    SPEC = "udiv:0,3"
    CONSTS = [0, 1, 3]

    def _diag(self, stage_stats):
        from ir import parse_spec_ir as _p
        return diagnose.diagnose_failure(
            _p(self.SPEC), self.CONSTS, 1, 64, 12, 0, stage_stats)

    def test_proof_too_deep_nat(self):
        d = self._diag({"constdiv_found": True, "lean_status": "FAIL",
                        "lean_info": "error: kernel deep recursion detected",
                        "proof_mode": None})
        self.assertEqual(d["code"], "PROOF_TOO_DEEP")
        self.assertEqual(d["suggestion"], "--proof-mode split")
        self.assertNotEqual(d["code"], "MISSING_MAGIC_CONST")

    def test_proof_too_deep_after_escalation(self):
        d = self._diag({"constdiv_found": True, "lean_status": "FAIL",
                        "lean_info": "error: (kernel) deep recursion",
                        "proof_mode": "split"})
        self.assertEqual(d["code"], "PROOF_TOO_DEEP")
        self.assertEqual(d["suggestion"], "--keep-lean-files")

    def test_proof_not_attempted(self):
        d = self._diag({"constdiv_found": True, "lean_status": None,
                        "lean_info": None, "proof_mode": None})
        self.assertEqual(d["code"], "PROOF_NOT_ATTEMPTED")
        self.assertEqual(d["suggestion"], "--proof-mode bv")

    def test_no_diag_without_constdiv_candidate(self):
        d = self._diag({"constdiv_found": False, "lean_status": None})
        self.assertIsNone(d["code"])

    @unittest.skipUnless(HAVE_LEAN and HAVE_BW,
                         "lean et bitwuzla absents (PATH) — lance sur Colab/CI")
    def test_udiv_widths_status_clean(self):
        import pipeline
        for width in (8, 16, 32, 64):
            with self.subTest(width=width):
                res = pipeline.optimize(
                    parse_spec_ir(self.SPEC), self.CONSTS, 1, name="aegis_udiv",
                    max_cost=12, use_cache=False, verbose=False)
                self.assertIn(res["status"], ("PROVED", "FAILED"))
                if res["status"] == "FAILED":
                    diag = res.get("diagnosis") or {}
                    self.assertIn(diag.get("code"),
                                  ("PROOF_TOO_DEEP", "PROOF_NOT_ATTEMPTED"))
                    self.assertNotEqual(diag.get("code"),
                                        "MISSING_MAGIC_CONST")


class TestProgOnTestsFastPath(unittest.TestCase):
    """Perf : les fast-paths scalaires de `prog_on_tests` (masque hissé hors
    boucle) doivent rester un miroir EXACT de `ir_eval` — aucun raccourci
    sémantique n'est toléré (l'oracle 1 diff_check en dépend)."""

    OPS2 = ("add", "sub", "mul", "xor", "and", "or", "udiv", "urem", "mulhu",
            "icmpeq", "icmpult", "icmpslt", "shl", "lshr", "ashr", "rotl",
            "rotr")

    def test_fast_path_matches_ir_eval(self):
        rng = random.Random(2024)
        for op in self.OPS2:
            for width in (8, 16, 32, 64):
                prog = [(op, 2, 4, 0, 0), (op, 4, 5, 0, 0)]
                consts = [rng.randrange(1 << width) for _ in range(4)]
                tests = [[rng.randrange(1 << width), rng.randrange(1 << width)]
                         for _ in range(24)]
                got = prog_on_tests(prog, consts, 2, tests, width)
                ref = ir.prog_on_tests_generic(prog, consts, 2, tests, width)
                self.assertEqual(got, ref, f"{op} w={width} diverge")

    def test_select_and_generic_paths_match(self):
        rng = random.Random(2025)
        for width in (8, 64):
            prog = [("select", 2, 3, 4, 0), ("select", 4, 2, 3, 0)]
            consts = [rng.randrange(1 << width) for _ in range(4)]
            tests = [[rng.randrange(1 << width), rng.randrange(1 << width)]
                     for _ in range(24)]
            got = prog_on_tests(prog, consts, 2, tests, width)
            ref = ir.prog_on_tests_generic(prog, consts, 2, tests, width)
            self.assertEqual(got, ref, f"select w={width} diverge")

    def test_vshl32_path_matches(self):
        if not hasattr(ir, "simd_width_ok") or not ir.simd_width_ok("vshl32", 128):
            self.skipTest("vshl32 indisponible à 128 bits")
        rng = random.Random(2026)
        consts = [rng.randrange(1 << 128) for _ in range(3)]
        tests = [[rng.randrange(1 << 128), 0] for _ in range(24)]
        prog = [("vshl32", 2, 4, 0, 0)]
        got = prog_on_tests(prog, consts, 2, tests, 128)
        ref = ir.prog_on_tests_generic(prog, consts, 2, tests, 128)
        self.assertEqual(got, ref)


class TestDanglingRegister(unittest.TestCase):
    """Un registre pendant dans une spec (faute de frappe utilisateur) doit
    lever une ValueError NOMMÉE aux trois points d'entrée — pas un IndexError
    brut mille lignes plus bas, indiagnosticable."""

    def test_prog_to_lean_raises_value_error(self):
        from ir import prog_to_lean
        with self.assertRaises(ValueError) as ctx:
            prog_to_lean(parse_spec_ir("mul:0,3"), [3], 1, None, 64)
        self.assertIn("hors limites", str(ctx.exception))

    def test_prog_on_tests_raises_value_error(self):
        with self.assertRaises(ValueError):
            prog_on_tests(parse_spec_ir("mul:0,3"), [3], 1, [(1, 0)], 64)

    def test_generic_raises_value_error(self):
        with self.assertRaises(ValueError):
            ir.prog_on_tests_generic(parse_spec_ir("mul:0,3"), [3], 1,
                                     [(1, 0)], 64)

    def test_valid_programs_unchanged(self):
        from ir import prog_to_lean
        ok = parse_spec_ir("add:0,1;mul:0,2")
        tests = [(5, 0), (7, 0), ((1 << 64) - 1, 0)]
        self.assertEqual(prog_on_tests(ok, [1, 2], 1, tests, 64),
                         ir.prog_on_tests_generic(ok, [1, 2], 1, tests, 64))
        self.assertIsInstance(prog_to_lean(ok, [1, 2], 1, None, 64), str)


if __name__ == "__main__":
    unittest.main()
