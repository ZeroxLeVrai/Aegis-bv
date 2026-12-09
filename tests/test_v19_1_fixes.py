"""Tests correctifs post-audit V19.1 — dédup const_mul, coût DAG partagé,
filtres CI pull_request.

  - const_mul : étapes indexées par VALEUR de coefficient (le dédup par
    ensemble ne peut plus casser les indices), cible normalisée par le
    masque de largeur ;
  - egraph : le coût DAG compte chaque classe ENFANT unique une seule fois ;
  - ci.yml : pull_request.paths couvre au moins push.paths.
"""

import os
import random
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from ir import base_tests, prog_on_tests  # noqa: E402


class TestConstMulValueIndexed(unittest.TestCase):
    """Le dédup canonique ne doit jamais produire une chaîne injouable."""

    @staticmethod
    def _equiv(spec_c, prog, cconsts, width=64, n=200):
        rng = random.Random(0xC0FFEE + spec_c)
        tests = list(base_tests(1))
        for _ in range(n):
            tests.append((rng.getrandbits(width), 0))
        spec = [("mul", 0, 1, 0, 0)]
        return (prog_on_tests(spec, [spec_c], 1, tests, width)
                == prog_on_tests(prog, cconsts, 1, tests, width))

    def test_sweep_constants_all_equivalent(self):
        import const_mul
        found = 0
        for c in (45, 73, 7, 105, 21, 3, 191, 315, 255, 341, 501, 1365,
                  2 ** 20 + 1, 4104, 8193):
            r = const_mul.synthesize([("mul", 0, 1, 0, 0)], [c], 1)
            if r is None:
                continue
            prog, cconsts, cost = r
            self.assertLess(cost, 5, msg=f"C={c}")
            self.assertTrue(self._equiv(c, prog, cconsts),
                            msg=f"C={c} : chaîne non équivalente")
            found += 1
        self.assertGreaterEqual(found, 8, msg="couverture de chaînes attendue")

    def test_masked_target_width8(self):
        import const_mul
        # 511 ≡ 255 (mod 256) : la cible DOIT être normalisée par le masque.
        r = const_mul.synthesize([("mul", 0, 1, 0, 0)], [511], 1, width=8)
        self.assertIsNotNone(r)
        prog, cconsts, cost = r
        self.assertLess(cost, 5)
        self.assertTrue(self._equiv(511, prog, cconsts, width=8))

    def test_masked_target_width64(self):
        import const_mul
        # Constante hors domaine 64 bits : 2^64 + 7 ≡ 7 (mod 2^64).
        r = const_mul.synthesize([("mul", 0, 1, 0, 0)],
                                 [(1 << 64) + 7], 1, width=64)
        self.assertIsNotNone(r)
        prog, cconsts, cost = r
        self.assertEqual(cost, 2)
        self.assertTrue(self._equiv(7, prog, cconsts))

    def test_step_indices_resolved_by_value(self):
        import const_mul
        # 105 passe par le représentant -7 mod 2^64 : les opérandes des étapes
        # sont des VALEURS ; le replay doit les résoudre sans KeyError/SSA.
        r = const_mul.synthesize([("mul", 0, 1, 0, 0)], [105], 1)
        self.assertIsNotNone(r)
        prog, cconsts, _ = r
        import cache as cache_mod
        self.assertTrue(cache_mod._validate_prog(prog, cconsts, 1))


class TestDagCostSharing(unittest.TestCase):
    """Le coût DAG compte chaque classe enfant unique une seule fois."""

    def test_repeated_child_counted_once(self):
        from egraph import EGraph, _dag_cost_map
        g = EGraph()
        # prog : t0 = x+1 ; t1 = t0+t0 — la classe de t0 est référencée 2×.
        root = g.from_ir([("add", 0, 2, 0, 0), ("add", 3, 3, 0, 0)],
                         [0, 1], 1)
        costs = _dag_cost_map(g)
        leaf = g.find(0)
        t0 = g.find(3)
        self.assertEqual(costs[leaf], 0)
        self.assertEqual(costs[t0], 1)          # 1 + 0 + 0
        # Coût DAG = 1 (add) + 1 (classe t0 comptée UNE seule fois) = 2.
        # Ancien comportement (somme des enfants avec doublons) : 1 + 2×1 = 3.
        self.assertEqual(costs[g.find(root)], 2)

    def test_extract_still_sound_with_sharing(self):
        from egraph import EGraph, extract, saturate, tree_to_prog
        from ir import prog_on_tests
        g = EGraph()
        root = g.from_ir([("add", 0, 2, 0, 0), ("add", 3, 3, 0, 0)],
                         [0, 1], 1)
        saturate(g, max_rounds=4)
        prog, cconsts = tree_to_prog(extract(g, root), 1)
        tests = list(base_tests(1)) + [(12345678901234567, 0), (0, 0)]
        self.assertEqual(prog_on_tests(prog, cconsts, 1, tests),
                         prog_on_tests([("add", 0, 2, 0, 0),
                                        ("add", 3, 3, 0, 0)], [0, 1], 1, tests))


class TestCiPathFilters(unittest.TestCase):
    """pull_request.paths doit couvrir au moins push.paths (sinon une PR ne
    touchant que pyproject.toml / bench.py / alias… ne déclenche pas la CI)."""

    def _paths(self, block_name, text):
        # Parseur indenté : `  push:` / `  pull_request:` à 2 espaces,
        # `    paths:` à 4 espaces, entrées `      - "..."` à 6 espaces.
        lines = text.splitlines()
        out = []
        for i, ln in enumerate(lines):
            if ln.rstrip() != f"  {block_name}:":
                continue
            in_paths = False
            for cur in lines[i + 1:]:
                if not cur.startswith("    "):
                    return out
                if cur.rstrip() == "    paths:":
                    in_paths = True
                elif in_paths:
                    s = cur.strip()
                    if not s.startswith("- "):
                        return out
                    out.append(s[2:].strip().strip('"'))
            return out
        return out

    def test_pull_request_paths_cover_push_paths(self):
        path = os.path.join(ROOT, ".github", "workflows", "ci.yml")
        with open(path, encoding="utf-8") as f:
            text = f.read()
        push = self._paths("push", text)
        pr = self._paths("pull_request", text)
        self.assertTrue(push, "push.paths introuvable")
        self.assertTrue(pr, "pull_request.paths introuvable")
        missing = [p for p in push if p not in pr]
        self.assertEqual(missing, [],
                         msg=f"chemins manquants dans pull_request.paths : {missing}")


if __name__ == "__main__":
    unittest.main()
