"""Tests V20 — const_mul, budget A7, latence, export C/Rust, scan en lot.

Cœur exécutable SANS outil externe (ni rustc, ni Lean, ni Bitwuzla, ni gcc) :
les étages moteur/SMT/juge sont mockés. Les validations natives sont gardées
par @unittest.skipUnless.
"""

import os
import random
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import cli  # noqa: E402
import const_mul  # noqa: E402
import emitcode  # noqa: E402
import pipeline  # noqa: E402
from ir import (base_tests, parse_spec_ir, prog_cost,  # noqa: E402
                prog_latency, prog_on_tests)

HAVE_GCC = shutil.which("gcc") is not None
HAVE_RUSTC = shutil.which("rustc") is not None
HAVE_LEAN = shutil.which("lean") is not None


class TestConstMulChain(unittest.TestCase):
    @staticmethod
    def _equiv(c, prog, cconsts, width=64, n=200):
        rng = random.Random(0xC0FFEE + c)
        tests = list(base_tests(1, width))
        tests += [(rng.getrandbits(width), 0) for _ in range(n)]
        spec = [("mul", 0, 1, 0, 0)]
        return (prog_on_tests(spec, [c], 1, tests, width)
                == prog_on_tests(prog, cconsts, 1, tests, width))

    def test_historical_constants_equivalent_and_cheaper(self):
        for c in (45, 73, 105, 21, 315, 191):
            r = const_mul.synthesize([("mul", 0, 1, 0, 0)], [c], 1)
            self.assertIsNotNone(r, msg=f"C={c}")
            prog, cconsts, cost = r
            self.assertLess(cost, 5)
            self.assertTrue(self._equiv(c, prog, cconsts), msg=f"C={c}")

    def test_deterministic_chain(self):
        for c in (45, 73, 105):
            self.assertEqual(const_mul._shortest_chain(c, 64),
                             const_mul._shortest_chain(c, 64))

    def test_sweep_coverage(self):
        found = 0
        for c in (45, 73, 7, 105, 21, 3, 191, 315, 255, 341, 501, 1365,
                  2 ** 20 + 1, 4104, 8193):
            r = const_mul.synthesize([("mul", 0, 1, 0, 0)], [c], 1)
            if r is None:
                continue
            prog, cconsts, cost = r
            self.assertLess(cost, 5)
            self.assertTrue(self._equiv(c, prog, cconsts))
            found += 1
        self.assertGreaterEqual(found, 8)

    def test_masked_target_width8(self):
        r = const_mul.synthesize([("mul", 0, 1, 0, 0)], [511], 1, width=8)
        self.assertIsNotNone(r)
        prog, cconsts, cost = r
        self.assertLess(cost, 5)
        self.assertTrue(self._equiv(511, prog, cconsts, width=8))

    def test_ssa_operands_precede_destination(self):
        import cache as cache_mod
        for c in (45, 73, 105):
            prog, cconsts, _ = const_mul.synthesize(
                [("mul", 0, 1, 0, 0)], [c], 1)
            self.assertTrue(cache_mod._validate_prog(prog, cconsts, 1))


class TestPipelineRaceBudget(unittest.TestCase):
    SPEC = parse_spec_ir("mul:0,4")
    CONSTS = [0, 1, 3, 73]

    def _run(self, race, with_candidate):
        rec = {}

        def rec_smt(*a, **k):
            rec["budget"] = k.get("time_budget")
            return (None, None, None, "UNKNOWN")

        cm = (const_mul.synthesize(self.SPEC, self.CONSTS, 1)
              if with_candidate else None)
        with mock.patch.object(pipeline, "optimize_ir", return_value=None), \
             mock.patch.object(pipeline.const_mul, "synthesize", return_value=cm), \
             mock.patch.object(pipeline.engine, "compile_engine", return_value=None), \
             mock.patch.object(pipeline.engine, "run_engine",
                               return_value=(None, 0, "EXHAUSTED_NO_CANDIDATE")), \
             mock.patch.object(pipeline, "synthesize_with_consts", side_effect=rec_smt), \
             mock.patch.object(pipeline, "symbolic_equiv_ir_status",
                               return_value=("UNSAT", None)), \
             mock.patch.object(pipeline, "certify_ex", return_value=("OK", "", 0.0, None)), \
             mock.patch.object(pipeline, "record_rule", return_value=None), \
             mock.patch.object(pipeline.cache_mod, "lookup", return_value=None):
            res = pipeline.optimize(self.SPEC, self.CONSTS, 1, max_cost=4,
                                    smt_instrs=4, smt_time_budget=300,
                                    smt_bonus_s=5, race=race,
                                    use_cache=False, verbose=False)
        return res, rec

    def test_specialized_candidate_skips_race(self):
        res, rec = self._run(True, True)
        self.assertNotIn("budget", rec)
        self.assertEqual(res["status"], "PROVED")
        self.assertEqual(res["cost"], 4)

    def test_race_full_budget_when_no_candidate(self):
        _res, rec = self._run(True, False)
        self.assertEqual(rec["budget"], 300)

    def test_unknown_is_never_certified(self):
        res, _ = self._run(True, False)
        self.assertEqual(res["status"], "FAILED")

    def test_sequential_and_race_both_skip_for_specialized_candidate(self):
        _a, ra = self._run(True, True)
        _b, rb = self._run(False, True)
        self.assertNotIn("budget", ra)
        self.assertNotIn("budget", rb)


class TestLatency(unittest.TestCase):
    def test_mul_three_cycles(self):
        self.assertEqual(prog_latency([("mul", 0, 1, 0, 0)], [0, 1], 1), 3)

    def test_sequential_chain(self):
        seq = [("shl", 0, 2, 0, 0), ("add", 5, 0, 0, 0),
               ("shl", 6, 3, 0, 0), ("add", 7, 5, 0, 0)]
        self.assertEqual(prog_latency(seq, [0, 1, 2, 3], 1), 4)

    def test_ilp_shorter_than_cost(self):
        par = [("add", 0, 0, 0, 0), ("add", 0, 0, 0, 0), ("add", 2, 3, 0, 0)]
        self.assertEqual(prog_latency(par, [0, 1], 1), 2)
        self.assertLess(prog_latency(par, [0, 1], 1), prog_cost(par))

    def test_empty_and_shift(self):
        self.assertEqual(prog_latency([], [0, 1], 1), 0)
        self.assertEqual(prog_latency([("shl", 0, 2, 0, 0)], [0, 1, 3], 1), 1)


class TestLatencyTieBreak(unittest.TestCase):
    SPEC = parse_spec_ir("mul:0,4")
    CONSTS = [0, 1, 3, 73]
    SEQ = ([("shl", 0, 2, 0, 0), ("add", 5, 0, 0, 0),
            ("shl", 6, 3, 0, 0), ("add", 7, 5, 0, 0)], [0, 1, 3, 73], 4)
    PAR = ([("add", 0, 0, 0, 0), ("add", 0, 0, 0, 0),
            ("add", 3, 4, 0, 0), ("add", 3, 4, 0, 0)], [0, 1], 4)

    def _run(self, flag):
        env = dict(os.environ)
        env.pop("AEGIS_LATENCY_TIEBREAK", None)
        if flag:
            env["AEGIS_LATENCY_TIEBREAK"] = "1"
        with mock.patch.dict(os.environ, env, clear=True), \
             mock.patch.object(pipeline, "optimize_ir", return_value=self.SEQ), \
             mock.patch.object(pipeline.const_mul, "synthesize", return_value=self.PAR), \
             mock.patch.object(pipeline.engine, "compile_engine", return_value=None), \
             mock.patch.object(pipeline.engine, "run_engine",
                               return_value=(None, 0, "EXHAUSTED_NO_CANDIDATE")), \
             mock.patch.object(pipeline, "synthesize_with_consts",
                               return_value=(None, None, None, "UNKNOWN")), \
             mock.patch.object(pipeline, "verify_candidate", return_value=(True, None)), \
             mock.patch.object(pipeline, "certify_ex", return_value=("OK", "", 0.0, None)), \
             mock.patch.object(pipeline, "record_rule", return_value=None), \
             mock.patch.object(pipeline.cache_mod, "lookup", return_value=None):
            return pipeline.optimize(self.SPEC, self.CONSTS, 1, max_cost=4,
                                     smt_instrs=4, use_cache=False, verbose=False)

    def test_disabled_by_default(self):
        res = self._run(False)
        self.assertEqual(res["cost"], 4)
        # 0.5.0 : la sélection finale par cycles réels (uarch_select_proved)
        # s'applique dès DEUX candidats prouvés, sans --arch — le candidat
        # constmul à plus faible latence analytique gagne (l'ancien
        # « premier prouvé gagne » est restauré par AEGIS_UARCH=0).
        self.assertEqual(res["stage"], "constmul")

    def test_enabled_prefers_lower_latency(self):
        res = self._run(True)
        self.assertEqual(res["cost"], 4)
        self.assertEqual(res["stage"], "constmul")

    def test_latency_fields_exposed(self):
        res = self._run(True)
        self.assertIn("latency", res)
        self.assertIn("spec_latency", res)
        self.assertEqual(res["spec_latency"], 3)

    def test_equivalent_imm_variants_are_proved_once(self):
        egraph = [("shl", 0, 1, 0, 3), ("add", 0, 3, 0, 0),
                  ("shl", 0, 2, 0, 6), ("add", 4, 5, 0, 0)]
        constmul = [("shl", 0, 1, 0, 0), ("add", 0, 3, 0, 0),
                    ("shl", 0, 2, 0, 0), ("add", 4, 5, 0, 0)]
        calls = []

        def certify(*_args, **_kwargs):
            calls.append(1)
            return ("OK", "", 0.0, None)

        with mock.patch.object(pipeline, "optimize_ir",
                               return_value=(egraph, [3, 6], 4)), \
             mock.patch.object(pipeline.const_mul, "synthesize",
                               return_value=(constmul, [3, 6], 4)), \
             mock.patch.object(pipeline.engine, "compile_engine", return_value=None), \
             mock.patch.object(pipeline.engine, "run_engine",
                               return_value=(None, 0, "EXHAUSTED_NO_CANDIDATE")), \
             mock.patch.object(pipeline, "synthesize_with_consts",
                               return_value=(None, None, None, "NO_SMT")), \
             mock.patch.object(pipeline, "verify_candidate", return_value=(True, None)), \
             mock.patch.object(pipeline, "certify_ex", side_effect=certify), \
             mock.patch.object(pipeline, "record_rule", return_value=None), \
             mock.patch.object(pipeline.cache_mod, "lookup", return_value=None), \
             mock.patch.object(pipeline.cache_mod, "store", return_value=None), \
             mock.patch("lean_judge.certify_polymorphic_ex",
                        return_value=("NO_LEAN", "", None)):
            res = pipeline.optimize(self.SPEC, self.CONSTS, 1, max_cost=4,
                                    smt_instrs=4, use_cache=False, verbose=False)
        self.assertEqual(res["status"], "PROVED")
        self.assertEqual(len(calls), 1)

    def test_meaningful_immediates_remain_distinct(self):
        for op in ("lut3", "vextract32", "vinsert32"):
            first = [(op, 0, 1, 2, 1)]
            second = [(op, 0, 1, 2, 2)]
            self.assertNotEqual(pipeline._candidate_key(first, [0, 1]),
                                pipeline._candidate_key(second, [0, 1]))


def _proved_res(prog, consts, cost=2, spec_cost=5):
    return {"status": "PROVED", "prog": prog, "consts": consts,
            "cost": cost, "spec_cost": spec_cost, "lean": "theorem t : True := trivial",
            "latency": 2, "spec_latency": 3, "stage": "constmul"}


def body_type(w):
    return {8: "uint8_t", 16: "uint16_t",
            32: "uint32_t", 64: "uint64_t"}[w]


class TestEmitCode(unittest.TestCase):
    PROG = [("shl", 0, 2, 0, 0), ("add", 3, 0, 0, 0)]
    CONSTS = [0, 1, 1]

    def test_refuses_every_non_proved_status(self):
        for st in ("FAILED", "CANDIDATE", "CACHED", "TIMEOUT", "UNKNOWN"):
            res = _proved_res(self.PROG, self.CONSTS)
            res["status"] = st
            with self.assertRaises(emitcode.EmitRefused, msg=st):
                emitcode.emit_c(res, 1)
            with self.assertRaises(emitcode.EmitRefused, msg=st):
                emitcode.emit_rust(res, 1)

    def test_refusal_writes_no_file(self):
        res = _proved_res(self.PROG, self.CONSTS)
        res["status"] = "FAILED"
        d = tempfile.mkdtemp(prefix="v20_emit_")
        path = os.path.join(d, "out.c")
        try:
            with self.assertRaises(emitcode.EmitRefused):
                emitcode.write_emitted(res, path, "c", 1)
            self.assertFalse(os.path.exists(path))
        finally:
            shutil.rmtree(d, ignore_errors=True)

    def test_c_generation_typed_and_annotated(self):
        res = _proved_res(self.PROG, self.CONSTS)
        for w, t in ((8, "uint8_t"), (16, "uint16_t"),
                     (32, "uint32_t"), (64, "uint64_t")):
            src = emitcode.emit_c(res, 1, width=w)
            self.assertIn(t, src)
            self.assertIn("PROVED", src)
            self.assertIn("SHA-256", src)
            self.assertIn("MINIMALITÉ NON ÉTABLIE", src)

    def test_rust_generation_uses_wrapping(self):
        res = _proved_res([("add", 0, 0, 0, 0), ("mul", 3, 0, 0, 0)], [0, 1])
        src = emitcode.emit_rust(res, 1, width=64)
        self.assertIn("wrapping_add", src)
        self.assertIn("wrapping_mul", src)
        self.assertIn("-> u64", src)

    def test_refuses_simd_and_non_constant_shift(self):
        res = _proved_res([("vadd32", 0, 1, 0, 0)], [0, 1])
        with self.assertRaises(emitcode.EmitRefused):
            emitcode.emit_c(res, 1, width=128)
        bad = _proved_res([("shl", 0, 0, 0, 0)], [0, 1])
        with self.assertRaises(emitcode.EmitRefused):
            emitcode.emit_c(bad, 1)

    def test_zero_shift_has_no_undefined_behavior(self):
        res = _proved_res([("rotl", 0, 2, 0, 0)], [0, 1, 0])
        src = emitcode.emit_c(res, 1, width=64)
        self.assertNotIn(">> 64", src)
        self.assertNotIn("<< 64", src)

    @unittest.skipUnless(HAVE_GCC, "gcc indisponible")
    def test_differential_against_ir(self):
        """Le C émis doit reproduire ir.ir_eval sur des entrées aléatoires."""
        prog = [("shl", 0, 2, 0, 0), ("add", 5, 1, 0, 0),
                ("xor", 6, 3, 0, 0), ("or", 7, 4, 0, 0)]
        consts = [1, 3, 5, 15]
        res = _proved_res(prog, consts)
        d = tempfile.mkdtemp(prefix="v20_diff_")
        try:
            for w in (8, 16, 32, 64):
                body = emitcode.emit_c(res, 1, name="k", width=w)
                body = body.replace("static ", "", 1)
                rng = random.Random(1234 + w)
                m = (1 << w) - 1
                pts = [0, 1, m, m >> 1, 1 << (w - 1)]
                pts += [rng.getrandbits(w) for _ in range(40)]
                calls = "\n".join(
                    f'    printf("%llu\\n", (unsigned long long)k(({body_type(w)}){p}ULL));'
                    for p in pts)
                src = (body + "\n#include <stdio.h>\nint main(void){\n"
                       + calls + "\n    return 0;\n}\n")
                cf = os.path.join(d, f"k{w}.c")
                exe = os.path.join(d, f"k{w}")
                with open(cf, "w", encoding="utf-8") as f:
                    f.write(src)
                r = subprocess.run(["gcc", "-std=c99", "-O2", "-Wall",
                                    "-Werror", cf, "-o", exe],
                                   capture_output=True, text=True, timeout=120)
                self.assertEqual(r.returncode, 0, msg=r.stderr[:800])
                out = subprocess.run([exe], capture_output=True, text=True,
                                     timeout=60)
                got = [int(v) for v in out.stdout.split()]
                exp = prog_on_tests(prog, consts, 1,
                                    [(p, 0) for p in pts], w)
                self.assertEqual(got, exp, msg=f"width={w}")
        finally:
            shutil.rmtree(d, ignore_errors=True)


class TestScanBatchFallback(unittest.TestCase):
    """--scan-file : lot, dichotomie, repli portable, refus fail-closed."""

    def _blocks(self, n):
        return ([{"func": f"f{i}", "index": i, "inputs": 1, "n_inputs": 1,
                  "prog": parse_spec_ir("mul:0,3"), "consts": [0, 1, 7]}
                 for i in range(n)], [])

    def _res(self, i):
        return {"status": "CANDIDATE", "cost": 2, "stage": "constmul",
                "prog": [("shl", 0, 2, 0, 0), ("add", 3, 0, 0, 0)],
                "consts": [0, 1, 1], "seconds": 0.1,
                "targ_lean": "x", "cand_lean": "y", "lean": "code"}

    def _args(self, out, jsonp=None):
        import argparse
        return argparse.Namespace(
            scan_file="dummy.ll", out=out, json=jsonp, max_cost=4,
            smt_instrs=4, no_cache=True, engine_threads=1)

    def _run(self, batch_side, run_lean_status="OK"):
        d = tempfile.mkdtemp(prefix="v20_scan_")
        out = os.path.join(d, "Certified.lean")
        try:
            with mock.patch("frontend.scan_file", return_value=self._blocks(2)), \
                 mock.patch.object(cli, "optimize",
                                   side_effect=lambda p, c, n, **k: self._res(n)), \
                 mock.patch.object(cli, "certify_batch", side_effect=batch_side), \
                 mock.patch.object(cli, "run_lean",
                                   return_value=(run_lean_status, "", 0.1)), \
                 mock.patch.object(cli, "build_suite", return_value="suite"):
                rc = cli._run_scan(self._args(out))
            return rc, os.path.exists(out)
        finally:
            shutil.rmtree(d, ignore_errors=True)

    def test_batch_all_ok_no_fallback(self):
        def side(entries, path, **k):
            return ({e[0]: ("OK", e[0], 0.1) for e in entries}, "code", 0.1)
        rc, written = self._run(side)
        self.assertEqual(rc, 0)
        self.assertTrue(written)

    def test_bisection_isolates_and_portable_retry_succeeds(self):
        calls = {"n": 0}

        def side(entries, path, **k):
            calls["n"] += 1
            names = [e[0] for e in entries]
            if len(entries) == 2:
                return ({n: ("FAIL", "lot poisoned", 0.1) for n in names},
                        "code", 0.1)
            if len(entries) == 1 and calls["n"] <= 3:
                return ({names[0]: ("OK", names[0], 0.1)}, "code", 0.1)
            return ({names[0]: ("OK", "repli portable", 0.1)}, "code", 0.1)

        rc, written = self._run(side)
        self.assertEqual(rc, 0)
        self.assertTrue(written)
        self.assertGreater(calls["n"], 1)

    def test_unproved_block_refuses_artifact(self):
        def side(entries, path, **k):
            return ({e[0]: ("FAIL", "preuve invalide", 0.1) for e in entries},
                    "code", 0.1)
        rc, written = self._run(side)
        self.assertEqual(rc, 4)
        self.assertFalse(written)

    def test_recomposed_suite_must_be_reverified(self):
        def side(entries, path, **k):
            if len(entries) == 2:
                return ({e[0]: ("FAIL", "poisoned", 0.1) for e in entries},
                        "code", 0.1)
            return ({entries[0][0]: ("OK", "ok", 0.1)}, "code", 0.1)
        rc, written = self._run(side, run_lean_status="FAIL")
        self.assertEqual(rc, 4)
        self.assertFalse(written)


@unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
class TestEngineContractUnchanged(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import engine
        cls.engine = engine
        engine.compile_engine()

    def test_zero_budget_still_budget_exhausted(self):
        prog, _c, st = self.engine.run_engine(
            parse_spec_ir("xor:0,1"), [0, 1], 2, max_cost=4, node_budget=0)
        self.assertIsNone(prog)
        self.assertEqual(st, "BUDGET_EXHAUSTED")

    def test_mul73_cost_unchanged(self):
        prog, cost, st = self.engine.run_engine(
            parse_spec_ir("mul:0,4"), [0, 1, 3, 73], 1, max_cost=4,
            node_budget=40_000_000, threads=1)
        self.assertEqual(st, "FOUND")
        self.assertEqual(cost, 4)


if __name__ == "__main__":
    unittest.main()
