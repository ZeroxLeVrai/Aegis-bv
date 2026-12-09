"""Tests V17 — régressions critiques et nouveaux garde-fous.

  - shift-const LLVM collecté en passe 1 (bug V15 : 255/256 sorties fausses) ;
  - cache thread-safe : stores concurrents ne perdent plus d'entrées ;
  - _invalidate recharge frais (n'écrase pas un store concurrent) ;
  - warm-start CEGIS déterministe et sans débordement ;
  - --seen-bits accepté ; prove_minimality reste exact (pas d'early-abort).
"""

import os
import shutil
import sys
import tempfile
import threading
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from frontend import parse_ll  # noqa: E402
from ir import MASK, parse_spec_ir, prog_cost, prog_on_tests  # noqa: E402
import cache as cache_mod  # noqa: E402
from smt_synth import _warm_tests  # noqa: E402
from ir import base_tests  # noqa: E402

HAVE_RUSTC = shutil.which("rustc") is not None


def ll(body, params="i64 %x"):
    return f"define i64 @f({params}) {{\n{body}\n}}\n"


class TestLateShiftConst(unittest.TestCase):
    def test_add_then_shl(self):
        text = ll("  %a = add i64 %x, 1\n  %b = shl i64 %a, 3\n  ret i64 %b")
        prog, consts, n = parse_ll(text)
        for x in range(256):
            got = prog_on_tests(prog, consts, n, [(x, 0)])[0]
            self.assertEqual(got, ((x + 1) << 3) & MASK, msg=f"x={x}")

    def test_shl_then_add(self):
        text = ll("  %a = shl i64 %x, 3\n  %b = add i64 %a, 1\n  ret i64 %b")
        prog, consts, n = parse_ll(text)
        for x in range(256):
            got = prog_on_tests(prog, consts, n, [(x, 0)])[0]
            self.assertEqual(got, ((x << 3) + 1) & MASK, msg=f"x={x}")

    def test_two_shifts_distinct_amts(self):
        text = ll("  %a = shl i64 %x, 3\n  %b = add i64 %a, 2\n"
                  "  %c = shl i64 %b, 5\n  ret i64 %c")
        prog, consts, n = parse_ll(text)
        for x in range(256):
            got = prog_on_tests(prog, consts, n, [(x, 0)])[0]
            self.assertEqual(got, (((x << 3) + 2) << 5) & MASK, msg=f"x={x}")

    def test_shift_amt_collected_once(self):
        text = ll("  %a = add i64 %x, 1\n  %b = shl i64 %a, 3\n  ret i64 %b")
        _prog, consts, _n = parse_ll(text)
        self.assertEqual(consts.count(3), 1)

    def test_indented_closing_brace(self):
        text = "define i64 @f(i64 %x) {\n  %a = add i64 %x, 1\n  ret i64 %a\n  }\n"
        prog, consts, n = parse_ll(text)
        self.assertEqual(prog_on_tests(prog, consts, n, [(41, 0)])[0], 42)


class TestCacheThreadSafe(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="v17_cache_")
        self._old = os.environ.get("V13_CACHE")
        os.environ["V13_CACHE"] = os.path.join(self.tmp, "verified_cache.json")
        cache_mod.clear()

    def tearDown(self):
        if self._old is None:
            os.environ.pop("V13_CACHE", None)
        else:
            os.environ["V13_CACHE"] = self._old
        shutil.rmtree(self.tmp, ignore_errors=True)

    def test_concurrent_stores_no_loss(self):
        from ir import prog_to_lean
        from lean_judge import build_lean
        spec = parse_spec_ir("add:0,0")
        cand = [("shl", 0, 2, 0, 1)]
        lean = build_lean("t", prog_to_lean(spec, [0, 1], 1),
                          prog_to_lean(cand, [0, 1], 1), 1)
        errs = []

        def store(i):
            try:
                fp = cache_mod.fingerprint(spec, [0, 1], 1) + f"_{i}"
                cache_mod.store(fp, cache_mod.build_entry(
                    "t", spec, [0, 1], cand, [0, 1], 1, lean, cost=1))
            except Exception as e:
                errs.append(e)

        ts = [threading.Thread(target=store, args=(i,)) for i in range(24)]
        [t.start() for t in ts]
        [t.join() for t in ts]
        self.assertEqual(errs, [])
        self.assertEqual(len(cache_mod._load()), 24)

    def test_invalidate_does_not_clobber_other_entries(self):
        from ir import prog_to_lean
        from lean_judge import build_lean
        spec = parse_spec_ir("add:0,0")
        cand = [("shl", 0, 2, 0, 1)]
        lean = build_lean("t", prog_to_lean(spec, [0, 1], 1),
                          prog_to_lean(cand, [0, 1], 1), 1)
        fp_a = cache_mod.fingerprint(spec, [0, 1], 1) + "_a"
        fp_b = cache_mod.fingerprint(spec, [0, 1], 1) + "_b"
        entry = cache_mod.build_entry("t", spec, [0, 1], cand, [0, 1], 1, lean, cost=1)
        cache_mod.store(fp_a, dict(entry))
        cache_mod.store(fp_b, dict(entry))
        # lookup de A avec verify qui échoue → invalide A, B doit rester.
        got = cache_mod.lookup(fp_a, "t", spec, [0, 1], 1,
                               lambda *_a: ("FAIL", "", 0.0))
        self.assertIsNone(got)
        self.assertIn(fp_b, cache_mod._load())


class TestWarmStart(unittest.TestCase):
    def test_deterministic(self):
        base = base_tests(1, 64)
        a = _warm_tests(base, 1, 64, 32)
        b = _warm_tests(base, 1, 64, 32)
        self.assertEqual(a, b)
        self.assertGreater(len(a), len(base))

    def test_no_overflow_width128(self):
        base = base_tests(1, 128)
        out = _warm_tests(base, 1, 128, 32)
        self.assertLessEqual(len(out), 32)


@unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
class TestEngineV17(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import engine
        cls.engine = engine
        engine.compile_engine()

    def test_seen_bits_override_accepted(self):
        prog, cost, status = self.engine.run_engine(
            parse_spec_ir("add:0,1"), [0, 1], 2, max_cost=1,
            node_budget=50_000, seen_bits=12, threads=1)
        self.assertIn(status, ("FOUND", "BUDGET_EXHAUSTED",
                               "EXHAUSTED_WITH_HEURISTIC_DEDUP"))
        if prog is not None:
            self.assertEqual(prog_cost(prog), cost)

    def test_prove_minimality_exact_path(self):
        # Chemin prove_minimality : pas d'early-abort heuristique ; le
        # résultat FOUND reste intégralement égal.
        spec = parse_spec_ir("mul:0,4")
        prog, cost, status = self.engine.run_engine(
            spec, [0, 1, 3, 73], 1, max_cost=4, node_budget=40_000_000,
            threads=1, dedup="prove_minimality")
        if prog is not None:
            tests = [(x, 0) for x in (0, 1, 7, 255, 2**63, MASK, 123456789)]
            self.assertEqual(prog_on_tests(prog, [0, 1, 3, 73], 1, tests),
                             [(x * 73) & MASK for x, _ in tests])


if __name__ == "__main__":
    unittest.main()
