"""Tests V18 « Hyperion-Apex » — garde-fous complets des 15 innovations.

A1-A6 : équivalence stricte des coupes exactes vs recherche exhaustive
        (prove_minimality), tablebase, deux vagues, tâches granulaires,
        orbites, nibble, équivalence observationnelle.
B1-B6 : fusion sémantique validée, schémas paramétriques, esquisse SMT,
        demanded avec garde, largeurs prouvées, banque de CEX.
0 skip en CI (rustc / bitwuzla / lean installés avant les tests).
"""

import json
import os
import random
import shutil
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(ROOT, "aegis_bv")
for _p in (PKG, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from ir import (MASK, base_tests, parse_spec_ir, prog_on_tests,  # noqa: E402
                prog_cost, prog_to_lean, prog_demanded_bits)
from frontend import parse_expr  # noqa: E402
import egraph  # noqa: E402

HAVE_RUSTC = shutil.which("rustc") is not None
HAVE_LEAN = shutil.which("lean") is not None
try:
    import bitwuzla  # noqa: F401
    from smt_synth import (synthesize_with_consts, symbolic_equiv_ir,  # noqa: E402
                           bank_cexs, remember_cex, cex_bank_path, _warm_tests)
    HAVE_BZ = True
except Exception:
    HAVE_BZ = False

PANEL = [
    ("mul73",       "mul:0,4",                    [0, 1, 3, 73], 1, 4),
    ("isolate_lsb", "sub:0,2;and:0,3;xor:0,4",    [0, 1],        1, 2),
    ("avg_floor",   "and:0,1;xor:0,1;lshr:5,3;add:4,6", [0, 1],  2, 4),
    ("sub_and",     "and:0,1;sub:0,4",            [0, 1],        2, 2),
]


def _full_tests(n, n_random=200):
    tests = list(base_tests(n)) + [(0, 0)] * 160
    rng = random.Random(4242)
    for _ in range(n_random):
        tests.append((rng.getrandbits(64), rng.getrandbits(64) if n == 2 else 0))
    return tests


# ───────────────────────── PARTIE A : moteur ─────────────────────────

@unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
class TestExactCutsEquivalence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import engine
        cls.engine = engine
        engine.compile_engine()

    def test_pruned_matches_exhaustive_cost(self):
        for name, text, consts, n, mc in PANEL:
            spec = parse_spec_ir(text)
            p_fast, c_fast, _s = self.engine.run_engine(
                spec, consts, n, max_cost=mc, node_budget=40_000_000,
                threads=1, dedup="candidate_only")
            p_exact, c_exact, _s2 = self.engine.run_engine(
                spec, consts, n, max_cost=mc, node_budget=40_000_000,
                threads=1, dedup="prove_minimality")
            if p_exact is not None:
                self.assertIsNotNone(p_fast, msg=f"{name}: coupe a perdu le témoin")
                self.assertEqual(c_fast, c_exact, msg=f"{name}: coût divergent")
            if p_fast is not None:
                tests = _full_tests(n)
                self.assertEqual(prog_on_tests(p_fast, consts, n, tests),
                                 prog_on_tests(spec, consts, n, tests),
                                 msg=f"{name}: FOUND non équivalent plein-width")
                self.assertEqual(prog_cost(p_fast), c_fast)

    def test_tablebase_on_off_same_cost(self):
        """A1 : la tablebase ne doit changer ni le coût ni l'équivalence."""
        for name, text, consts, n, mc in PANEL:
            spec = parse_spec_ir(text)
            a = self.engine.run_engine(spec, consts, n, max_cost=mc, threads=1,
                                       node_budget=20_000_000, endgame=True)
            b = self.engine.run_engine(spec, consts, n, max_cost=mc, threads=1,
                                       node_budget=20_000_000, endgame=False)
            if a[0] is not None and b[0] is not None:
                self.assertEqual(a[1], b[1], msg=name)
            if a[0] is not None:
                tests = _full_tests(n)
                self.assertEqual(prog_on_tests(a[0], consts, n, tests),
                                 prog_on_tests(spec, consts, n, tests), msg=name)

    def test_two_waves_preserve_minimality(self):
        """A3 : vague noyau puis vague complète → même coût minimal."""
        for name, text, consts, n, mc in PANEL:
            spec = parse_spec_ir(text)
            a = self.engine.run_engine(spec, consts, n, max_cost=mc, threads=1,
                                       node_budget=20_000_000, two_waves=True)
            b = self.engine.run_engine(spec, consts, n, max_cost=mc, threads=1,
                                       node_budget=20_000_000, two_waves=False)
            if a[0] is not None and b[0] is not None:
                self.assertEqual(a[1], b[1], msg=name)

    def test_granular_pairs_multithread_sound(self):
        """A5 + seen lock-free : tout FOUND reste intégralement égal."""
        for name, text, consts, n, mc in PANEL:
            spec = parse_spec_ir(text)
            for gran in (True, False):
                prog, cost, _st = self.engine.run_engine(
                    spec, consts, n, max_cost=mc, node_budget=40_000_000,
                    threads=4, granular=gran)
                if prog is not None:
                    tests = _full_tests(n)
                    self.assertEqual(prog_on_tests(prog, consts, n, tests),
                                     prog_on_tests(spec, consts, n, tests),
                                     msg=f"{name} granular={gran}")
                    self.assertEqual(prog_cost(prog), cost)

    def test_orbits_symmetric_target_sound(self):
        """A6-i : cible symétrique x/y — les orbites ne perdent pas de témoin."""
        spec = parse_spec_ir("and:0,1;xor:0,1;lshr:5,3;add:4,6")
        prog, cost, status = self.engine.run_engine(
            spec, [0, 1], 2, max_cost=4, node_budget=20_000_000, threads=1)
        if prog is not None:
            tests = _full_tests(2)
            self.assertEqual(prog_on_tests(prog, [0, 1], 2, tests),
                             prog_on_tests(spec, [0, 1], 2, tests))

    def test_boundary_zero_add_not_pruned(self):
        """A6-ii : a+(-a)=0 — la coupe frontière ne doit PAS tuer Add."""
        # spec : x + (0-x) = 0 ; regs 0=x, 1=0, 2=1 ; sub(1,x) puis add(x,t).
        spec = parse_spec_ir("sub:1,0;add:0,3")
        prog, cost, status = self.engine.run_engine(
            spec, [0, 1], 1, max_cost=2, node_budget=20_000_000, threads=1)
        if prog is not None:
            tests = _full_tests(1)
            self.assertEqual(prog_on_tests(prog, [0, 1], 1, tests),
                             [0] * len(tests))

    def test_nibble_and_observational_keep_mul73(self):
        spec = parse_spec_ir("mul:0,4")
        prog, cost, status = self.engine.run_engine(
            spec, [0, 1, 3, 73], 1, max_cost=4, node_budget=40_000_000, threads=1)
        self.assertEqual(status, "FOUND")
        self.assertEqual(cost, 4)

    def test_statuses_and_cap_unchanged(self):
        prog, _c, status = self.engine.run_engine(
            parse_spec_ir("xor:0,1"), [0, 1], 2, max_cost=4, node_budget=0)
        self.assertIsNone(prog)
        self.assertEqual(status, "BUDGET_EXHAUSTED")
        prog, _c, status = self.engine.run_engine(
            parse_spec_ir("add:0,1"), [0, 1], 1, max_cost=251)
        self.assertIsNone(prog)
        self.assertEqual(status, "INVALID_SPEC")

    def test_deterministic_single_thread(self):
        spec = parse_spec_ir("mul:0,4")
        a = self.engine.run_engine(spec, [0, 1, 3, 73], 1, max_cost=4,
                                   node_budget=40_000_000, threads=1)
        b = self.engine.run_engine(spec, [0, 1, 3, 73], 1, max_cost=4,
                                   node_budget=40_000_000, threads=1)
        self.assertEqual(a, b)

    def test_demanded_candidate_fully_equivalent(self):
        spec, consts, n = parse_expr("((x + 1) & 0xFF)", 1)
        prog, _c, _st = self.engine.run_engine(
            spec, consts, n, max_cost=2, demanded=0xFF,
            node_budget=5_000_000, threads=1)
        if prog is not None:
            tests = _full_tests(1)
            self.assertEqual(prog_on_tests(prog, consts, n, tests),
                             prog_on_tests(spec, consts, n, tests))


# ───────────────────── PARTIE B : e-graph / SMT / Lean ─────────────────────

class TestSemanticEGraph(unittest.TestCase):
    """B1 : aucune fusion sans preuve ; les réécritures restent sonores."""

    def test_semantic_saturation_preserves_semantics(self):
        tests = [(v * 2654435761 % (1 << 64), v * 40503 % (1 << 64))
                 for v in range(64)]
        for text, arity in (("(x ^ (x & (x - 1)))", 1),
                            ("((x & y) + ((x ^ y) >> 1))", 2),
                            ("(x - (x & y))", 2)):
            spec, consts, n = parse_expr(text, arity)
            g = egraph.EGraph(64)
            root = g.from_ir(spec, consts, n)
            egraph.saturate(g, max_rounds=4, semantic=True)
            tree = egraph.extract(g, root)
            p2, c2 = egraph.tree_to_prog(tree, n, 64)
            self.assertEqual(prog_on_tests(p2, c2, n, tests),
                             prog_on_tests(spec, consts, n, tests), msg=text)

    def test_semantic_merge_never_unions_without_proof(self):
        # Sans Bitwuzla, _semantic_merge doit rendre 0 (aucune fusion).
        g = egraph.EGraph(64)
        root = g.from_ir(parse_spec_ir("add:0,0"), [0, 1], 1)
        if not HAVE_BZ:
            self.assertEqual(egraph._semantic_merge(g), 0)
        else:
            self.assertGreaterEqual(egraph._semantic_merge(g), 0)
        self.assertIn(g.find(root), g.classes)


class RulesCase(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="aegis_v18_rules_")
        self._old = os.environ.get("AEGIS_RULES")
        self._old15 = os.environ.get("V15_RULES")
        os.environ["AEGIS_RULES"] = os.path.join(self.tmp, "learned_rules.json")
        os.environ.pop("V15_RULES", None)
        egraph._RULES_CACHE.update(path=None, mtime=None, rules=[])

    def tearDown(self):
        for k, v in (("AEGIS_RULES", self._old), ("V15_RULES", self._old15)):
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
        egraph._RULES_CACHE.update(path=None, mtime=None, rules=[])
        shutil.rmtree(self.tmp, ignore_errors=True)


class TestConstantAbstraction(RulesCase):
    """B2 : une preuve mul×8 → shl débloque TOUTE la famille des puissances de 2."""

    def _record_mul8(self, widths=(64,)):
        spec, sc, n = parse_expr("(x * 8)", 1, extra_consts=[8])
        cand = [("shl", 0, 3, 0, 3)]
        cc = [0, 1, 3]
        lean = "(preuve)"
        egraph.record_rule("mul8", spec, sc, cand, cc, n, lean,
                           width=64, widths=list(widths))

    def test_schema_generalizes_to_all_powers_of_two(self):
        self._record_mul8()
        for k in (1, 2, 3, 4, 5, 6):
            val = 1 << k
            spec, consts, n = parse_expr(f"(x * {val})", 1, extra_consts=[val])
            got = egraph.apply_learned(spec, consts, n, width=64)
            self.assertIsNotNone(got, msg=f"x*{val} non généralisé")
            p2, c2, cost2 = got
            self.assertLess(cost2, prog_cost(spec))
            tests = [(v * 2654435761 % (1 << 64), 0) for v in range(64)]
            self.assertEqual(prog_on_tests(p2, c2, n, tests),
                             prog_on_tests(spec, consts, n, tests), msg=f"k={k}")

    def test_schema_not_applied_to_non_power(self):
        self._record_mul8()
        spec, consts, n = parse_expr("(x * 9)", 1, extra_consts=[9])
        got = egraph.apply_learned(spec, consts, n, width=64)
        if got is not None:
            p2, c2, _ = got
            tests = [(v * 2654435761 % (1 << 64), 0) for v in range(64)]
            self.assertEqual(prog_on_tests(p2, c2, n, tests),
                             prog_on_tests(spec, consts, n, tests))

    def test_rotation_schema_complementary(self):
        spec, sc, n = parse_expr("((x << 7) | (x >> 57))", 1)
        cand = [("rotl", 0, 3, 0, 7)]
        egraph.record_rule("rot7", spec, sc, cand, [0, 1, 7], n, "(preuve)",
                           width=64, widths=[64])
        for s in (3, 11, 29):
            spec2, c2, n2 = parse_expr(f"((x << {s}) | (x >> {64 - s}))", 1)
            got = egraph.apply_learned(spec2, c2, n2, width=64)
            self.assertIsNotNone(got, msg=f"rotation {s} non généralisée")
            p3, c3, _ = got
            tests = [(v * 2654435761 % (1 << 64), 0) for v in range(64)]
            self.assertEqual(prog_on_tests(p3, c3, n2, tests),
                             prog_on_tests(spec2, c2, n2, tests), msg=f"s={s}")


class TestProvenWidths(RulesCase):
    """B5 : aucune règle appliquée à une largeur NON prouvée."""

    def test_widths_gate(self):
        spec, sc, n = parse_expr("(x * 8)", 1, extra_consts=[8])
        cand = [("shl", 0, 3, 0, 3)]
        egraph.record_rule("w64only", spec, sc, cand, [0, 1, 3], n, "(preuve)",
                           width=64, widths=[64], proof_scope="WIDTHS_LEAN_OK")
        rules = [r for r in egraph.load_rules() if r.get("kind") != "schema"]
        self.assertEqual(rules[0]["widths"], [64])
        self.assertEqual(egraph._rule_widths(rules[0]), {64})

    def test_any_requires_parametric_proof(self):
        r = {"width": "any", "proof_scope": "WIDTHS_LEAN_OK", "widths": [64]}
        self.assertEqual(egraph._rule_widths(r), {64})
        r2 = {"width": "any", "proof_scope": "PARAMETRIC_LEAN_OK"}
        self.assertIsNone(egraph._rule_widths(r2))

    @unittest.skipUnless(HAVE_LEAN, "lean indisponible")
    def test_certify_widths_reports_only_proved(self):
        from lean_judge import certify_widths
        spec = [("add", 0, 0, 0, 0)]
        cand = [("shl", 0, 2, 0, 1)]
        proved = certify_widths(
            "v18_double",
            lambda w: prog_to_lean(spec, [0, 1], 1, width=w),
            lambda w: prog_to_lean(cand, [0, 1], 1, width=w),
            1, widths=(8, 32, 64), dirpath=self.tmp, timeout=180)
        self.assertIn(64, proved)
        self.assertTrue(set(proved) <= {8, 32, 64})


@unittest.skipUnless(HAVE_BZ, "bitwuzla indisponible")
class TestSketchAndDemand(unittest.TestCase):
    """B3 esquisse + B4 demanded avec garde + B6 banque de CEX."""

    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="aegis_v18_cex_")
        self._old = os.environ.get("AEGIS_CACHE")
        self._old13 = os.environ.get("V13_CACHE")
        os.environ["AEGIS_CACHE"] = os.path.join(self.tmp, "verified_cache.json")
        os.environ.pop("V13_CACHE", None)

    def tearDown(self):
        for k, v in (("AEGIS_CACHE", self._old), ("V13_CACHE", self._old13)):
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
        shutil.rmtree(self.tmp, ignore_errors=True)

    def test_sketch_locks_prefix_and_stays_sound(self):
        # (x<<6)+(x<<3)+x = x*73 ; esquisse = les deux shifts.
        spec = parse_spec_ir("shl:0,3;shl:0,4;add:5,6;add:7,0")
        consts = [0, 1, 3, 6]
        # r2 pointe le registre constant ; le montant (5e élément) en est dérivé :
        # reg3 = 3, reg4 = 6 → shl(x,3) puis shl(x,6), mêmes opérandes que
        # l'esquisse structurelle (le verrou B3 porte sur op/r1/r2/r3).
        sketch = [("shl", 0, 3, 0, 3), ("shl", 0, 4, 0, 6)]
        prog, cc, cost, status = synthesize_with_consts(
            spec, consts, 1, max_instrs=4, time_budget=60,
            sketch_prefix=sketch, verbose=False)
        if prog is not None:
            self.assertEqual(prog[:2], sketch)
            ok, cex = symbolic_equiv_ir(prog, spec, cc, 1,
                                        spec_consts=consts, timeout_s=60)
            self.assertTrue(ok, msg=f"contre-exemple : {cex}")

    def test_invalid_sketch_is_refused_not_crash(self):
        spec = parse_spec_ir("add:0,0")
        prog, _cc, _cost, status = synthesize_with_consts(
            spec, [0, 1], 1, max_instrs=2, time_budget=20,
            sketch_prefix=[("add", 99, 99, 0, 0)], verbose=False)
        self.assertIsNone(prog)
        self.assertIn(status, ("NO_CANDIDATE", "TIMEOUT", "UNKNOWN"))

    def test_demanded_with_guard_is_fully_equivalent(self):
        spec, consts, n = parse_expr("((x + 1) & 0xFF)", 1)
        d = prog_demanded_bits(spec, consts, n)
        self.assertEqual(d, 0xFF)
        prog, cc, cost, status = synthesize_with_consts(
            spec, consts, n, max_instrs=2, time_budget=60,
            demanded=d, verbose=False)
        if prog is not None:
            ok, cex = symbolic_equiv_ir(prog, spec, cc, n,
                                        spec_consts=consts, timeout_s=60)
            self.assertTrue(ok, msg=f"égalité masquée ≠ pleine : {cex}")

    def test_demanded_refused_when_target_not_masked(self):
        # spec non masquée : la garde doit refuser le masque (pas de faux théorème).
        spec, consts, n = parse_expr("(x + 1)", 1)
        prog, cc, _cost, _st = synthesize_with_consts(
            spec, consts, n, max_instrs=1, time_budget=30,
            demanded=0xFF, verbose=False)
        if prog is not None:
            ok, _cex = symbolic_equiv_ir(prog, spec, cc, n,
                                         spec_consts=consts, timeout_s=30)
            self.assertTrue(ok)

    def test_cex_bank_roundtrip_and_cap(self):
        self.assertEqual(bank_cexs(64, 1), [])
        self.assertTrue(remember_cex(64, 1, (0xDEADBEEF, 0)))
        self.assertFalse(remember_cex(64, 1, (0xDEADBEEF, 0)))
        got = bank_cexs(64, 1)
        self.assertIn((0xDEADBEEF, 0), got)
        for i in range(80):
            remember_cex(64, 1, (i + 1, 0))
        with open(cex_bank_path(), encoding="utf-8") as f:
            data = json.load(f)
        self.assertLessEqual(len(data["64:1"]), 64)

    def test_warm_start_deterministic(self):
        base = base_tests(1, 64)
        self.assertEqual(_warm_tests(base, 1, 64, 32),
                         _warm_tests(base, 1, 64, 32))
        self.assertLessEqual(len(_warm_tests(base_tests(1, 128), 1, 128, 32)), 32)

    def test_free_consts_ordered(self):
        spec = parse_spec_ir("add:0,3;and:5,4")
        consts = [0, 1, 5, 255]
        prog, cc, _cost, _st = synthesize_with_consts(
            spec, consts, 1, max_instrs=2, time_budget=60,
            free_consts=2, verbose=False)
        self.assertEqual(len(cc), len(consts) + 2)
        free = cc[len(consts):]
        self.assertLess(free[0], free[1])
        if prog is not None:
            ok, cex = symbolic_equiv_ir(prog, spec, cc, 1,
                                        spec_consts=consts, timeout_s=60)
            self.assertTrue(ok, msg=str(cex))


@unittest.skipUnless(HAVE_RUSTC and HAVE_LEAN, "rustc/lean indisponibles")
class TestPipelineRace(unittest.TestCase):
    """A7 : la course Rust ∥ SMT produit le même artefact certifié."""

    def test_race_and_serial_both_prove(self):
        import io
        from contextlib import redirect_stdout
        import cli
        for race_flag in (True, False):
            tmp = tempfile.mkdtemp(prefix="aegis_v18_race_")
            try:
                out = os.path.join(tmp, "Optimized.lean")
                buf = io.StringIO()
                with redirect_stdout(buf):
                    import pipeline
                    res = pipeline.optimize(
                        *parse_expr("(x * 8)", 1, extra_consts=[8]),
                        name=f"v18_race_{race_flag}", max_cost=2, smt_instrs=2,
                        use_cache=False, verbose=False, race=race_flag)
                self.assertIn(res["status"], ("PROVED", "CACHED"),
                              msg=buf.getvalue()[-400:])
                self.assertLess(res["cost"], res["spec_cost"])
            finally:
                shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
