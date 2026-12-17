"""Tests de soundness de l'e-graph : règles sonores, pas de récursion,
invariants de rebuild, vérification Bitwuzla des réécritures."""

import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from egraph import EGraph, extract, saturate, tree_to_prog  # noqa: E402
from ir import MASK, ir_eval, op_cost, prog_cost, prog_on_tests  # noqa: E402
from frontend import parse_expr  # noqa: E402

import unittest  # noqa: E402
from unittest import mock  # noqa: E402

try:
    # Sonde le module RÉEL : smt_synth importe bitwuzla paresseusement,
    # donc son import seul ne prouve pas que le solveur est disponible.
    import bitwuzla  # noqa: F401
    from smt_synth import symbolic_equiv_ir
    HAVE_BZ = True
except Exception:
    HAVE_BZ = False

TESTS = [(v * 2654435761 % (1 << 32), v * 40503 % (1 << 32))
         for v in range(256)]


def build(prog, consts=(0, 1), n_inputs=1):
    g = EGraph()
    root = g.from_ir(prog, list(consts), n_inputs)
    return g, root


def extracted(prog, consts=(0, 1), n_inputs=1, max_rounds=6):
    g, root = build(prog, consts, n_inputs)
    saturate(g, max_rounds=max_rounds)
    best = extract(g, root)
    return tree_to_prog(best, n_inputs)


def runs(prog, consts, n_inputs):
    return [prog_on_tests(prog, consts, n_inputs, [t])[0] for t in TESTS]


class TestIdempotence(unittest.TestCase):
    def test_and_xx_reduces_to_x(self):
        p2, c2 = extracted([("and", 0, 0, 0, 0)])
        self.assertLessEqual(prog_cost(p2), 1)
        self.assertEqual(runs(p2, c2, 1),
                         runs([("and", 0, 0, 0, 0)], [0, 1], 1))

    def test_or_xx_reduces_to_x(self):
        p2, c2 = extracted([("or", 0, 0, 0, 0)])
        self.assertLessEqual(prog_cost(p2), 1)
        self.assertEqual(runs(p2, c2, 1),
                         runs([("or", 0, 0, 0, 0)], [0, 1], 1))

    def test_sub_xx_is_zero(self):
        p2, c2 = extracted([("sub", 0, 0, 0, 0)])
        self.assertLessEqual(prog_cost(p2), 1)
        self.assertTrue(all(v == 0 for v in runs(p2, c2, 1)))

    def test_xor_xx_is_zero(self):
        p2, c2 = extracted([("xor", 0, 0, 0, 0)])
        self.assertLessEqual(prog_cost(p2), 1)
        self.assertTrue(all(v == 0 for v in runs(p2, c2, 1)))

    def test_no_recursion_error_on_self_referencing_classes(self):
        for op in ("and", "or", "xor", "sub"):
            extracted([(op, 0, 0, 0, 0)], max_rounds=10)


class TestSoundRules(unittest.TestCase):
    def test_not_of_x_minus_1_is_neg_x(self):
        spec = parse_expr("~(x - 1)", 1)
        orig = runs(spec[0], spec[1], 1)
        p2, c2 = extracted(spec[0], spec[1])
        self.assertLess(prog_cost(p2), prog_cost(spec[0]))
        self.assertEqual(runs(p2, c2, 1), orig)

    def test_xor_cancel(self):
        spec = parse_expr("(x ^ y) ^ y", 2)
        orig = runs(spec[0], spec[1], 2)
        p2, c2 = extracted(spec[0], spec[1], 2)
        self.assertEqual(runs(p2, c2, 2), orig)
        self.assertLess(prog_cost(p2), prog_cost(spec[0]))

    def test_sub_add_cancel(self):
        spec = parse_expr("(x + y) - y", 2)
        orig = runs(spec[0], spec[1], 2)
        p2, c2 = extracted(spec[0], spec[1], 2)
        self.assertEqual(runs(p2, c2, 2), orig)

    def test_complementary_shifts_merge_into_rotl(self):
        spec = parse_expr("((x << 7) | (x >> 57))", 1)
        p2, c2 = extracted(spec[0], spec[1])
        self.assertLess(prog_cost(p2), prog_cost(spec[0]))
        self.assertEqual(runs(p2, c2, 1), runs(spec[0], spec[1], 1))
        self.assertTrue(any(p[0] == "rotl" for p in p2))

    def test_mul_by_power_of_two_becomes_shl(self):
        spec = parse_expr("(x * 8)", 1, extra_consts=[8])
        p2, c2 = extracted(spec[0], spec[1])
        self.assertLess(prog_cost(p2), prog_cost(spec[0]))
        self.assertEqual(runs(p2, c2, 1), runs(spec[0], spec[1], 1))


class TestFalseRuleFixed(unittest.TestCase):
    def test_not_of_1_minus_y_is_not_neg_y(self):
        """~(1-y) = y-2 en Z/2^64, PAS -y (contre-exemple y=3 : ~(1-3) = 1
        alors que -y = 2^64-3)."""
        y = 3
        not_1_minus_y = (~(1 - y)) & MASK
        neg_y = (-y) & MASK
        self.assertNotEqual(not_1_minus_y, neg_y)
        self.assertEqual(not_1_minus_y, (y - 2) & MASK)

    def test_not_1_minus_y_extraction_preserves_semantics(self):
        spec = parse_expr("~(1 - y)", 2)
        p2, c2 = extracted(spec[0], spec[1], 2)
        self.assertEqual(runs(p2, c2, 2), runs(spec[0], spec[1], 2))

    def test_no_rule_maps_not_1_minus_y_to_neg_y(self):
        spec = parse_expr("~(1 - y)", 2)
        p2, c2 = extracted(spec[0], spec[1], 2)
        for y in range(64):
            got = prog_on_tests(p2, c2, 2, [(0, y)])[0]
            self.assertEqual(got, (~(1 - y)) & MASK, msg=f"y={y}")
            self.assertEqual(got, (y - 2) & MASK, msg=f"y={y}")


class TestRebuildInvariants(unittest.TestCase):
    def _invariants(self, prog, consts=(0, 1), n_inputs=1):
        g, root = build(prog, consts, n_inputs)
        saturate(g, max_rounds=6)
        for key, cid in g.enodes.items():
            self.assertIn(g.find(cid), g.classes)
            self.assertIn(key, g.classes[g.find(cid)])
        for cid, enodes in g.classes.items():
            for key in enodes:
                self.assertEqual(g.enodes.get(key), cid)
        return g, root

    def test_invariants_after_union_heavy_saturation(self):
        self._invariants(parse_expr("(x ^ (x & (x - 1)))", 1)[0])

    def test_invariants_two_inputs(self):
        self._invariants(parse_expr("((x & y) + ((x ^ y) >> 1))", 2)[0],
                         n_inputs=2)

    def test_extract_acyclic_even_after_cycles(self):
        g, root = self._invariants([("or", 0, 0, 0, 0)])
        best = extract(g, root)
        p2, c2 = tree_to_prog(best, 1)
        self.assertEqual(runs(p2, c2, 1),
                         runs([("or", 0, 0, 0, 0)], [0, 1], 1))


@unittest.skipUnless(HAVE_BZ, "bitwuzla indisponible")
class TestRewritesVerifiedByBitwuzla(unittest.TestCase):
    def _check(self, spec_prog, spec_consts, n_inputs, cand_prog, cand_consts):
        ok, cex = symbolic_equiv_ir(cand_prog, spec_prog, cand_consts,
                                    n_inputs, spec_consts=spec_consts,
                                    timeout_s=60)
        self.assertTrue(ok, msg=f"SAT contre-exemple : {cex}")

    def test_and_xx(self):
        p2, c2 = extracted([("and", 0, 0, 0, 0)])
        self._check([("and", 0, 0, 0, 0)], [0, 1], 1, p2, c2)

    def test_xor_xx(self):
        p2, c2 = extracted([("xor", 0, 0, 0, 0)])
        self._check([("xor", 0, 0, 0, 0)], [0, 1], 1, p2, c2)

    def test_not_x_minus_1(self):
        spec = parse_expr("~(x - 1)", 1)
        p2, c2 = extracted(spec[0], spec[1])
        self._check(spec[0], spec[1], 1, p2, c2)

    def test_xor_cancel(self):
        spec = parse_expr("(x ^ y) ^ y", 2)
        p2, c2 = extracted(spec[0], spec[1], 2)
        self._check(spec[0], spec[1], 2, p2, c2)

    def test_rotl_merge(self):
        spec = parse_expr("((x << 7) | (x >> 57))", 1)
        p2, c2 = extracted(spec[0], spec[1])
        self._check(spec[0], spec[1], 1, p2, c2)

    def test_not_1_minus_y_identity(self):
        spec = parse_expr("~(1 - y)", 2)
        p2, c2 = extracted(spec[0], spec[1], 2)
        self._check(spec[0], spec[1], 2, p2, c2)


class TestExtractDagExactCompose(unittest.TestCase):
    """V25.0 : extract_dag_exact ne doit plus s'essouffler sur les
    expressions composées — optimize_ir sur (x*45)+(y*73) retourne un
    candidat de coût 10 (< 11) rapidement, sans retomber sur le glouton."""

    def test_compose_xy45_73_cost10(self):
        import io
        import time
        from contextlib import redirect_stdout
        from egraph import optimize_ir
        from ir import parse_spec_ir
        spec = parse_spec_ir("mul:0,4;mul:1,5;add:6,7")
        consts = [0, 1, 45, 73]
        t0 = time.time()
        buf = io.StringIO()
        with redirect_stdout(buf):
            r = optimize_ir(spec, consts, 2, width=64)
        self.assertIsNotNone(r, "optimize_ir doit trouver un candidat")
        _prog, _csts, cost = r
        self.assertLess(cost, 11)
        self.assertEqual(cost, 10)
        # Budget temporel mesuré sur matériel natif : sous qemu-user
        # (job CI riscv64), l'émulation coûte ×5-10 — le budget ne juge
        # alors que la vitesse de l'émulateur, pas le moteur.
        if os.environ.get("AEGIS_EMULATED") == "1":
            self.skipTest("budget temporel natif non applicable sous émulation")
        self.assertLess(time.time() - t0, 5.0,
                        "extract_dag_exact ne doit plus épuiser max_states")


class TestExtractDagExactDeadBranch(unittest.TestCase):
    """extract_dag_exact : une branche morte plus chère ne doit pas gonfler
    le coût extrait — seules les e-classes atteintes depuis la racine avec
    les choix courants sont payées."""

    @staticmethod
    def _tree_dag_cost(t):
        memo = {}

        def rec(t):
            if t[0] in ("var", "const"):
                return 0
            if t in memo:
                return memo[t]
            memo[t] = op_cost(t[0]) + sum(rec(c) for c in t[1:])
            return memo[t]

        return rec(t)

    def test_dead_branch_not_charged(self):
        from egraph import extract_dag_exact
        g = EGraph(64)
        x0 = g.add(("var", 0))          # classe {var0, const3} après union
        x1 = g.add(("var", 1))
        c7 = g.add(("const", 7))
        c3 = g.add(("const", 3))
        m_dead = g.add(("mul", c3, c7))      # branche morte (via le and)
        m_cheap = g.add(("mul", x0, c7))     # représentant bon marché
        a_exp = g.add(("and", m_dead, x1))   # branche chère
        g.union(c3, x0)
        root = g.union(m_cheap, a_exp)
        tree = extract_dag_exact(g, root)
        self.assertEqual(self._tree_dag_cost(tree), 5,
                         f"branche morte facturée : {tree!r}")
        self.assertEqual(tree, ("mul", ("var", 0), ("const", 7)))

    def test_dead_branch_graph_still_sound_vs_greedy(self):
        from egraph import extract_dag_exact
        g = EGraph(64)
        x0 = g.add(("var", 0))
        c7 = g.add(("const", 7))
        c3 = g.add(("const", 3))
        m_dead = g.add(("mul", c3, c7))
        m_cheap = g.add(("mul", x0, c7))
        a_exp = g.add(("and", m_dead, x0))
        g.union(c3, x0)
        root = g.union(m_cheap, a_exp)
        tree = extract_dag_exact(g, root, max_states=2)  # repli glouton
        greedy = extract(g, root)
        self.assertLessEqual(self._tree_dag_cost(tree),
                             self._tree_dag_cost(greedy))


class TestExtractDagSharedChild(unittest.TestCase):
    def test_exact_search_uses_child_sharing_without_greedy_fallback(self):
        from egraph import extract_dag_exact, tree_to_prog

        spec = [
            ("add", 0, 1, 0, 0),
            ("add", 2, 0, 0, 0),
            ("add", 3, 1, 0, 0),
        ]
        g = EGraph(64)
        root = g.from_ir(spec, [1], 1)
        x = g.add(("var", 0))
        one = g.add(("const", 1))
        shared = g.add(("add", x, one))
        cheaper = g.add(("add", shared, shared))
        g.union(root, cheaper)

        with mock.patch("egraph.extract",
                        side_effect=AssertionError("unexpected greedy fallback")):
            tree = extract_dag_exact(g, root)

        prog, consts = tree_to_prog(tree, 1, 64)
        self.assertEqual(prog_cost(prog), 2)
        tests = [(0, 0), (1, 0), (7, 0), ((1 << 64) - 1, 0)]
        self.assertEqual(prog_on_tests(spec, [1], 1, tests, 64),
                         prog_on_tests(prog, consts, 1, tests, 64))


if __name__ == "__main__":
    unittest.main()
