"""Tests V15 — base de règles auto-apprises (egglog-like) : enregistrement
post-preuve, généralisation sonore par instanciation, refus des constantes
non conformes, isolation par largeur, robustesse du stockage."""

import json
import os
import shutil
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import egraph  # noqa: E402
from ir import parse_spec_ir, prog_cost, prog_on_tests  # noqa: E402
from frontend import parse_expr  # noqa: E402
from lean_judge import build_lean  # noqa: E402
from ir import prog_to_lean  # noqa: E402

TESTS = [(v * 2654435761 % (1 << 64), v * 40503 % (1 << 64))
         for v in range(256)]


class RulesCase(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="v15_rules_")
        self._old = os.environ.get("V15_RULES")
        os.environ["V15_RULES"] = os.path.join(self.tmp, "learned_rules.json")
        egraph._RULES_CACHE.update(path=None, mtime=None, rules=[])

    def tearDown(self):
        if self._old is None:
            os.environ.pop("V15_RULES", None)
        else:
            os.environ["V15_RULES"] = self._old
        egraph._RULES_CACHE.update(path=None, mtime=None, rules=[])
        shutil.rmtree(self.tmp, ignore_errors=True)

    def _record_mul8(self):
        spec, sconsts, n = parse_expr("(x * 8)", 1, extra_consts=[8])
        # r2 pointe le registre constant contenant 3 (source de vérité du shift,
        # cf. ir.shift_amt) : reg0=x, reg1=0, reg2=1, reg3=3.
        cand = [("shl", 0, 3, 0, 3)]
        cconsts = [0, 1, 3]
        lean = build_lean("rule_mul8",
                          prog_to_lean(spec, sconsts, n),
                          prog_to_lean(cand, cconsts, n), n)
        egraph.record_rule("rule_mul8", spec, sconsts,
                           cand, cconsts, n, lean)
        return (spec, sconsts, cand, cconsts, n, lean)


class TestRecording(RulesCase):
    def test_rule_stored_with_lean_sha(self):
        self._record_mul8()
        rules = egraph.load_rules()
        self.assertEqual(len(rules), 1)
        with open(os.environ["V15_RULES"]) as f:
            raw = json.load(f)
        self.assertEqual(len(raw["rules"][0]["lean_sha"]), 64)
        self.assertEqual(raw["rules"][0]["proof_status"], "LEAN_OK")

    def test_dedup(self):
        spec, sconsts, cand, cconsts, n, lean = self._record_mul8()
        self.assertFalse(egraph.record_rule("rule_mul8", spec, sconsts,
                                            cand, cconsts, n, lean))
        self.assertEqual(len(egraph.load_rules()), 1)

    def test_corrupt_json_is_ignored(self):
        with open(os.environ["V15_RULES"], "w") as f:
            f.write("{pas du json")
        self.assertEqual(egraph.load_rules(), [])


class TestGeneralization(RulesCase):
    def test_rule_applies_to_new_subtree(self):
        self._record_mul8()
        spec, consts, n = parse_expr("((x + y) * 8)", 2, extra_consts=[8])
        got = egraph.apply_learned(spec, consts, n)
        self.assertIsNotNone(got, msg="la règle généralisée doit matcher")
        p2, c2, cost2 = got
        self.assertLess(cost2, prog_cost(spec))
        orig = [prog_on_tests(spec, consts, n, [t])[0] for t in TESTS]
        rew = [prog_on_tests(p2, c2, n, [t])[0] for t in TESTS]
        self.assertEqual(orig, rew)

    def test_constant_mismatch_not_applied(self):
        self._record_mul8()
        spec, consts, n = parse_expr("(x * 9)", 1, extra_consts=[9])
        got = egraph.apply_learned(spec, consts, n)
        if got is not None:
            p2, c2, _ = got
            orig = [prog_on_tests(spec, consts, n, [t])[0] for t in TESTS]
            rew = [prog_on_tests(p2, c2, n, [t])[0] for t in TESTS]
            self.assertEqual(orig, rew)
        else:
            self.assertIsNone(got)

    def test_width_mismatch_not_applied(self):
        self._record_mul8()
        spec, consts, n = parse_expr("(x * 8)", 1, extra_consts=[8])
        self.assertIsNone(egraph.apply_learned(spec, consts, n, width=32))

    def test_optimize_ir_uses_learned_fast_path(self):
        self._record_mul8()
        spec, consts, n = parse_expr("((x ^ y) * 8)", 2, extra_consts=[8])
        got = egraph.optimize_ir(spec, consts, n)
        self.assertIsNotNone(got)
        p2, c2, cost2 = got
        self.assertLess(cost2, prog_cost(spec))
        orig = [prog_on_tests(spec, consts, n, [t])[0] for t in TESTS]
        rew = [prog_on_tests(p2, c2, n, [t])[0] for t in TESTS]
        self.assertEqual(orig, rew)


if __name__ == "__main__":
    unittest.main()
