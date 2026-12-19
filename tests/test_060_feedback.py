"""Tests 0.6.0 — retours Colab intégrés au chantier 0.6.0 :

  1. identités Hacker's Delight supplémentaires dans l'e-graph (sonores,
     vérifiées exhaustivement en 8 bits avant intégration) ;
  2. lookup --lean-db retenté sur la forme normalisée e-graph quand
     l'empreinte de la spec brute rate ;
  3. rendu LLVM des ops udiv/urem (diviseur constant non nul) et mulhu
     (expansion i128 zext+mul+lshr+trunc) dans --rewrite-ir ;
  4. ergonomie CLI : arité 2 auto-détectée dès que `y` apparaît, et
     avertissements SIMD émis au parsing (pas en fin de pipeline).

Contrat fail-closed intact : aucune de ces règles ne rend jamais un verdict,
les candidats restent re-vérifiés par les oracles ; un bloc douteux reste
inchangé ; une entrée lean-db douteuse n'est jamais servie.
"""

import io
import os
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import cli  # noqa: E402
import lean_library  # noqa: E402
from egraph import (EGraph, extract, optimize_ir, saturate,  # noqa: E402
                    tree_to_prog)
from frontend import parse_expr, scan_ll_blocks  # noqa: E402
from ir import prog_cost, prog_on_tests  # noqa: E402
from slicer import rewrite_ll_blocks  # noqa: E402

TESTS = [((v * 2654435761) & ((1 << 64) - 1),
          (v * 0x9E3779B97F4A7C15) & ((1 << 64) - 1))
         for v in range(128)]


def runs(prog, consts, n_inputs):
    return [prog_on_tests(prog, consts, n_inputs, [t], 64)[0] for t in TESTS]


class TestAutoArity(unittest.TestCase):
    def test_y_implies_arity_2(self):
        prog, consts, n = parse_expr("(x ^ y) & 1")
        self.assertEqual(n, 2)

    def test_no_y_stays_arity_1(self):
        prog, consts, n = parse_expr("x & 1")
        self.assertEqual(n, 1)

    def test_explicit_arity_2_unchanged(self):
        prog, consts, n = parse_expr("(x + y)", arity=2)
        self.assertEqual(n, 2)


class TestEgraphIdentities(unittest.TestCase):
    """Nouvelles identités sonores : fusion présente + équivalence sémantique."""

    def _graph(self, text):
        prog, consts, n = parse_expr(text)
        g = EGraph()
        root = g.from_ir(prog, consts, n)
        saturate(g)
        return g, root, prog, consts, n

    def _sound(self, g, root, prog, consts, n):
        best = extract(g, root)
        p2, c2 = tree_to_prog(best, n)
        self.assertEqual(runs(p2, c2, n), runs(prog, consts, n))

    def test_negated_add_normalizes_to_sub(self):
        # x + (0 - t) ≡ x - t : gain strict 5 → 4 à l'étage 0.
        prog, consts, n = parse_expr("(x | y) + (0 - ((x ^ y) >> 1))")
        out = optimize_ir(prog, consts, n, width=64)
        self.assertIsNotNone(out)
        p2, c2, cost2 = out
        self.assertLess(cost2, prog_cost(prog))
        self.assertEqual(runs(p2, c2, n), runs(prog, consts, n))

    def test_smear_plus_one_merges_with_lsb_form(self):
        # (x | (x-1)) + 1 ≡ x + (x & -x) — fusion e-classe, équivalence.
        g, root, prog, consts, n = self._graph("(((x | (x - 1)) + 1) & x)")
        cx = g.find(g.enodes[("var", 0)])
        found = False
        for key in g.enodes:
            if key[0] != "add" or len(key) != 3:
                continue
            for (uu, vv) in ((key[1], key[2]), (key[2], key[1])):
                if g.find(uu) != cx:
                    continue
                for e in g.classes.get(g.find(vv), []):
                    if e[0] != "and" or len(e) != 3:
                        continue
                    t = e[2] if g.find(e[1]) == cx else \
                        (e[1] if g.find(e[2]) == cx else None)
                    if t is None:
                        continue
                    for s in g.classes.get(g.find(t), []):
                        if s[0] != "sub" or len(s) != 3:
                            continue
                        zero_side, x_side = s[1], s[2]
                        if g.find(x_side) != cx:
                            zero_side, x_side = s[2], s[1]
                        if g.find(x_side) == cx and any(
                                k[0] == "const" and k[1] == 0 for k in
                                g.classes.get(g.find(zero_side), [])):
                            found = True
        self.assertTrue(found)
        self._sound(g, root, prog, consts, n)

    def test_and_not_y_rewrites_to_xor_form(self):
        # x & ~y ≡ x ^ (x & y).
        g, root, prog, consts, n = self._graph("(x & ~y)")
        cx = g.find(g.enodes[("var", 0)])
        found = any(
            key[0] == "xor" and len(key) == 3
            and (g.find(key[1]) == cx or g.find(key[2]) == cx)
            and any(e[0] == "and" and len(e) == 3
                    and (g.find(e[1]) == cx or g.find(e[2]) == cx)
                    for e in g.classes.get(
                        g.find(key[2] if g.find(key[1]) == cx else key[1]), []))
            for key in g.enodes)
        self.assertTrue(found)
        self._sound(g, root, prog, consts, n)

    def test_xor_and_self_rewrites_to_and_not(self):
        # (x ^ y) & x ≡ x & ~y : la classe racine gagne un and-enode
        # dont l'autre enfant porte le xor avec le masque complet.
        g, root, prog, consts, n = self._graph("((x ^ y) & x)")
        cx = g.find(g.enodes[("var", 0)])

        def has_mask(cid):
            return any(k[0] == "const" and k[1] == g.mask
                       for k in g.classes.get(g.find(cid), []))

        found = False
        for key in g.enodes:
            if key[0] != "and" or len(key) != 3:
                continue
            for (uu, vv) in ((key[1], key[2]), (key[2], key[1])):
                if g.find(uu) != cx:
                    continue
                for e in g.classes.get(g.find(vv), []):
                    if e[0] != "xor" or len(e) != 3:
                        continue
                    if has_mask(e[1]) or has_mask(e[2]):
                        found = True
        self.assertTrue(found)
        self._sound(g, root, prog, consts, n)

    def test_mask_below_lsb_normalizes(self):
        # ~x & (x-1) ≡ (x & -x) - 1.
        g, root, prog, consts, n = self._graph("(~x & (x - 1))")
        cx = g.find(g.enodes[("var", 0)])
        found = False
        for key in g.enodes:
            if key[0] != "sub" or len(key) != 3:
                continue
            if not any(k[0] == "const" and k[1] == 1
                       for k in g.classes.get(g.find(key[2]), [])):
                continue
            for e in g.classes.get(g.find(key[1]), []):
                if e[0] != "and" or len(e) != 3:
                    continue
                t = e[2] if g.find(e[1]) == cx else \
                    (e[1] if g.find(e[2]) == cx else None)
                if t is None:
                    continue
                for s in g.classes.get(g.find(t), []):
                    if s[0] != "sub" or len(s) != 3:
                        continue
                    zero_side, x_side = s[1], s[2]
                    if g.find(x_side) != cx:
                        zero_side, x_side = s[2], s[1]
                    if g.find(x_side) == cx and any(
                            k[0] == "const" and k[1] == 0 for k in
                            g.classes.get(g.find(zero_side), [])):
                        found = True
        self.assertTrue(found)
        self._sound(g, root, prog, consts, n)


_UMIN_RAW = [("icmpult", 0, 1, 0, 0), ("xor", 0, 1, 0, 0), ("sub", 2, 3, 0, 0),
             ("and", 4, 5, 0, 0), ("xor", 1, 6, 0, 0), ("add", 7, 2, 0, 0)]
_UMIN_CAND = [("icmpult", 0, 1, 0, 0), ("select", 2, 0, 1, 0)]


class TestLeanDbNormalizedLookup(unittest.TestCase):
    def test_fallback_hits_on_egraph_normalized_form(self):
        out = optimize_ir(_UMIN_RAW, [0], 2, width=64)
        self.assertIsNotNone(out)
        p2, c2, cost2 = out
        self.assertLess(cost2, prog_cost(_UMIN_RAW))
        self.assertEqual(runs(p2, c2, 2), runs(_UMIN_RAW, [0], 2))
        fp, _r2r = lean_library._canonical(p2, list(c2), 2, 64)
        entry = {"id": "test_umin", "source": "test", "width": 64,
                 "n_inputs": 2, "consts": [],
                 "spec": [tuple(i) for i in p2], "cand": list(_UMIN_CAND),
                 "notes": "test", "fp": fp}
        db = {lean_library._fp_to_str(fp): entry}
        with mock.patch.object(lean_library, "get_db", return_value=db):
            self.assertIsNone(propose_guarded(_UMIN_RAW, [0]))
            hit = lean_library.propose_lean_db(p2, c2, 2, width=64,
                                               use_lean_db=True)
        self.assertIsNotNone(hit)
        self.assertEqual(hit[2], 2)
        self.assertEqual(hit[0][-1][0], "select")
        self.assertEqual(runs(hit[0], hit[1], 2), runs(_UMIN_RAW, [0], 2))


def propose_guarded(prog, consts):
    """Lookup sur la spec brute : doit rater (forme non normalisée)."""
    return lean_library.propose_lean_db(prog, consts, 2, width=64,
                                        use_lean_db=True)


_LL = """define i64 @f(i64 %x) {
entry:
  %d = udiv i64 %x, 600
  ret i64 %d
}
"""


class TestRewriteIrDivMulhu(unittest.TestCase):
    def _block(self):
        blocks, _skipped = scan_ll_blocks(_LL)
        self.assertEqual(len(blocks), 1)
        return blocks[0]

    def _rewrite(self, prog, consts):
        b = self._block()
        omap = {(b["func"], b["index"]):
                {"prog": prog, "consts": consts, "n_inputs": b["n_inputs"]}}
        return rewrite_ll_blocks(_LL, omap)

    def test_udiv_constant_divisor_rendered(self):
        new_text, keys = self._rewrite([("udiv", 0, 1, 0, 0)], [600])
        self.assertEqual(len(keys), 1)
        self.assertIn("%d = udiv i64 %x, 600", new_text)

    def test_urem_constant_divisor_rendered(self):
        new_text, keys = self._rewrite([("urem", 0, 1, 0, 0)], [7])
        self.assertEqual(len(keys), 1)
        self.assertIn("%d = urem i64 %x, 7", new_text)

    def test_mulhu_expanded_to_i128(self):
        new_text, keys = self._rewrite([("mulhu", 0, 1, 0, 0)], [600])
        self.assertEqual(len(keys), 1)
        self.assertIn("zext i64 %x to i128", new_text)
        self.assertIn("zext i64 600 to i128", new_text)
        self.assertIn("mul i128", new_text)
        self.assertIn("lshr i128", new_text)
        self.assertIn("%d = trunc i128", new_text)

    def test_udiv_by_zero_const_left_unchanged(self):
        new_text, keys = self._rewrite([("udiv", 0, 1, 0, 0)], [0])
        self.assertEqual(keys, [])
        self.assertEqual(new_text, _LL)


class TestCliSimdEarlyWarnings(unittest.TestCase):
    def test_scanfile_simd_warns_early(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            try:
                cli.main(["--scan-file", "/nonexistent/aegis_missing.ll",
                          "--emit-simd-c", "/tmp/aegis_simd_out.c"])
            except Exception:
                pass
        self.assertIn("--emit-simd-c", buf.getvalue())

    def test_width_simd_warns_early(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            try:
                cli.main(["--spec", "bogus", "--emit-simd-c",
                          "/tmp/aegis_simd_out.c"])
            except Exception:
                pass
        self.assertIn("128, 256, 512", buf.getvalue())

    def test_scalar_ops_simd_warns_before_pipeline(self):
        failed = {"status": "FAILED", "cost": None, "spec_cost": 2,
                  "stage": None, "prog": None, "consts": None, "lean": None,
                  "lean_s": 0.0, "seconds": 1.0}
        with tempfile.TemporaryDirectory() as tmp:
            out = os.path.join(tmp, "simd.c")
            buf = io.StringIO()
            with redirect_stdout(buf):
                with mock.patch.object(cli, "optimize", return_value=failed):
                    code = cli.main(["--expr", "x | 1", "--no-cache",
                                     "--emit-simd-c", out,
                                     "--out", os.path.join(tmp, "o.lean")])
        self.assertIn("SIMD", buf.getvalue())
        self.assertIn("(or)", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
