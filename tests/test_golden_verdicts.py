"""Tests 0.5.6 — golden verdicts (benchmarks/golden.py).

La fixture embarque sources .ll + verdicts ; la vérification échoue si
un verdict change sans justification. Testée ici : conformité de la
fixture embarquée, régénération idempotente, détection des écarts, et
exclusion des statuts instables (TIMEOUT/EXCEPTION — dépendants des
budgets machine, pas du comportement du pipeline).
"""
import copy
import json
import os
import sys
import tempfile
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (ROOT, os.path.join(ROOT, "aegis_bv")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import benchmarks.golden as golden  # noqa: E402

FIXTURE = os.path.join(ROOT, "benchmarks", "golden_verdicts.json")


class TestGoldenVerdicts(unittest.TestCase):
    def test_fixture_exists_and_conforms(self):
        self.assertTrue(os.path.exists(FIXTURE))
        diffs = golden.check(FIXTURE)
        self.assertEqual(diffs, [])

    def test_fixture_covers_each_verdict(self):
        with open(FIXTURE, encoding="utf-8") as fh:
            fix = json.load(fh)
        reasons = set()
        blocks = 0
        for v in fix["verdicts"].values():
            for d in v["functions"].values():
                reasons.add(d["reason"])
                blocks += d["blocks"]
        self.assertEqual({"appel", "boucle", "mémoire", "largeur", None},
                         reasons)
        self.assertGreaterEqual(blocks, 4)

    def test_update_roundtrip_idempotent(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "g.json")
            with open(FIXTURE, encoding="utf-8") as fh:
                fix = json.load(fh)
            with open(path, "w", encoding="utf-8") as fh:
                json.dump(fix, fh)
            golden.update(path)
            self.assertEqual(golden.check(path), [])

    def test_reason_change_detected(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "g.json")
            with open(FIXTURE, encoding="utf-8") as fh:
                fix = json.load(fh)
            fix["verdicts"]["clang_idioms.ll"]["functions"]["hash128"][
                "reason"] = None
            with open(path, "w", encoding="utf-8") as fh:
                json.dump(fix, fh)
            diffs = golden.check(path)
            self.assertTrue(any("hash128" in d and "largeur" in d
                                for d in diffs))

    def test_block_count_change_detected(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "g.json")
            with open(FIXTURE, encoding="utf-8") as fh:
                fix = json.load(fh)
            fix["verdicts"]["clang_idioms.ll"]["functions"]["fmix64"][
                "blocks"] = 2
            with open(path, "w", encoding="utf-8") as fh:
                json.dump(fix, fh)
            diffs = golden.check(path)
            self.assertTrue(any("fmix64" in d for d in diffs))

    def test_new_function_detected(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "g.json")
            with open(FIXTURE, encoding="utf-8") as fh:
                fix = json.load(fh)
            del fix["verdicts"]["clang_idioms.ll"]["functions"]["clamp32"]
            with open(path, "w", encoding="utf-8") as fh:
                json.dump(fix, fh)
            diffs = golden.check(path)
            self.assertTrue(any("clamp32" in d for d in diffs))

    def test_unstable_status_not_compared(self):
        with open(FIXTURE, encoding="utf-8") as fh:
            fix = json.load(fh)
        fix = copy.deepcopy(fix)
        fix["statuses"] = {"clang_idioms.ll": {"fmix64": {"0": "TIMEOUT"}}}
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "g.json")
            with open(path, "w", encoding="utf-8") as fh:
                json.dump(fix, fh)
            with mock.patch.object(golden, "_oracles_present",
                                   return_value=True), \
                 mock.patch("benchmarks.spec_extract.run_prove",
                            return_value=[{"index": 0,
                                           "status": "PROVED",
                                           "cost": 5, "spec_cost": 9}]):
                diffs = golden.check(path, prove=True)
        self.assertEqual([d for d in diffs if "fmix64" in d], [])

    def test_stable_status_change_detected(self):
        with open(FIXTURE, encoding="utf-8") as fh:
            fix = json.load(fh)
        fix = copy.deepcopy(fix)
        fix["statuses"] = {"clang_idioms.ll": {"fmix64": {"0": "PROVED"}}}
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "g.json")
            with open(path, "w", encoding="utf-8") as fh:
                json.dump(fix, fh)
            with mock.patch.object(golden, "_oracles_present",
                                   return_value=True), \
                 mock.patch("benchmarks.spec_extract.run_prove",
                            return_value=[{"index": 0,
                                           "status": "REJECTED",
                                           "reason": "no_candidate",
                                           "cost": 5, "spec_cost": 9}]):
                diffs = golden.check(path, prove=True)
        self.assertTrue(any("fmix64" in d and "PROVED" in d
                            for d in diffs))

    def test_cli_check_exit_codes(self):
        self.assertEqual(golden.main([]), 0)
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "g.json")
            with open(FIXTURE, encoding="utf-8") as fh:
                fix = json.load(fh)
            fix["verdicts"]["spec_like.ll"]["functions"]["feistel1"][
                "blocks"] = 0
            with open(path, "w", encoding="utf-8") as fh:
                json.dump(fix, fh)
            self.assertEqual(golden.main(["--fixture", path]), 1)


if __name__ == "__main__":
    unittest.main()
