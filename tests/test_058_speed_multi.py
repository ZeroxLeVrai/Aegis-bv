"""Tests 0.5.8 — rapidité et usage ciblé de spec_extract.

Garanties testées :
  * DÉDUPLICATION des blocs identiques : un seul passage pipeline par
    contenu unique (même prog/consts/n_inputs ⇒ même théorème), résultat
    répliqué honnêtement (champ `dedup`), --no-dedup restaure le
    comportement N appels ;
  * --jobs auto résout vers ≥ 1 (nb de CPU plafonné à 8) ;
  * --functions filtre les fonctions traitées, refus propre (2) si
    aucune ne correspond ;
  * schéma aegis_spec/2 : meta (jobs, dedup, functions) + summary
    (blocks_unique, dedup_saved).

Aucun oracle requis : pipeline.optimize est mocké (statut factice) —
la validité des statuts réels reste couverte par la CI (oracles réels).
"""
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

from benchmarks.spec_extract import (  # noqa: E402
    _run_proofs_dedup, dedup_key, main)

TWO_IDENTICAL_ONE_DISTINCT = """\
define i64 @fm(i64 %x) {
entry:
  %r = mul i64 %x, 3
  ret i64 %r
}

define i64 @fm2(i64 %y) {
entry:
  %q = mul i64 %y, 3
  ret i64 %q
}

define i64 @fd(i64 %z) {
entry:
  %s = add i64 %z, 5
  ret i64 %s
}
"""


class TestDedup(unittest.TestCase):
    def _write(self, d, text=TWO_IDENTICAL_ONE_DISTINCT):
        src = os.path.join(d, "t.ll")
        with open(src, "w") as fh:
            fh.write(text)
        return src

    def test_dedup_key_same_content_same_key(self):
        import copy
        b = {"prog": [("mul", 0, 1, 0, 0)], "consts": [0, 1, 3],
             "n_inputs": 1}
        b2 = copy.deepcopy(b)
        b2["index"] = 99
        self.assertEqual(dedup_key(b), dedup_key(b2))
        b3 = dict(b, prog=[("add", 0, 1, 0, 0)])
        self.assertNotEqual(dedup_key(b), dedup_key(b3))

    def test_dedup_proves_once_replicates(self):
        entries = [
            {"name": "fa", "blocks": [
                {"index": 0, "prog": [("mul", 0, 1, 0, 0)],
                 "consts": [0, 1, 3], "n_inputs": 1}],
             "reason": None, "skips": []},
            {"name": "fb", "blocks": [
                {"index": 0, "prog": [("mul", 0, 1, 0, 0)],
                 "consts": [0, 1, 3], "n_inputs": 1}],
             "reason": None, "skips": []},
        ]
        PLAN = {"smt_budget": 1, "node_budget": 1, "threads": 1}
        with mock.patch("benchmarks.spec_extract._prove_entry",
                        side_effect=lambda e, p, c:
                        [{"status": "PROVED", "cost": 1, "spec_cost": 2}]) as m:
            results, info = _run_proofs_dedup(entries, PLAN, 1, False)
        self.assertEqual(m.call_count, 1)
        r = results[1][0]
        self.assertEqual(r["status"], "PROVED")
        self.assertTrue(r["dedup"])
        self.assertFalse(results[0][0]["dedup"])
        self.assertEqual(info, {"blocks_unique": 1, "blocks_total": 2,
                                "dedup_saved": 1})

    def test_no_dedup_flag_calls_pipeline_per_block(self):
        with tempfile.TemporaryDirectory() as d:
            src = self._write(d)
            out = os.path.join(d, "r.json")
            with mock.patch("pipeline.optimize",
                            return_value={"status": "PROVED", "cost": 1,
                                          "spec_cost": 2}) as m:
                self.assertEqual(main([src, "--prove", "--no-dedup",
                                       "--json", out]), 0)
            self.assertEqual(m.call_count, 3)

    def test_dedup_default_single_pipeline_call(self):
        with tempfile.TemporaryDirectory() as d:
            src = self._write(d)
            out = os.path.join(d, "r.json")
            with mock.patch("pipeline.optimize",
                            return_value={"status": "PROVED", "cost": 1,
                                          "spec_cost": 2}) as m:
                self.assertEqual(main([src, "--prove", "--json", out]), 0)
            self.assertEqual(m.call_count, 2)
            with open(out, encoding="utf-8") as fh:
                data = json.load(fh)
            by_name = {f["name"]: f for f in data["functions"]}
            self.assertEqual(
                by_name["fm2"]["results"][0]["status"], "PROVED")
            self.assertTrue(by_name["fm2"]["results"][0]["dedup"])
            self.assertFalse(by_name["fm"]["results"][0]["dedup"])
            self.assertEqual(data["summary"]["blocks_unique"], 2)
            self.assertEqual(data["summary"]["dedup_saved"], 1)


class TestJobsAutoAndFunctions(unittest.TestCase):
    def _write(self, d):
        src = os.path.join(d, "t.ll")
        with open(src, "w") as fh:
            fh.write(TWO_IDENTICAL_ONE_DISTINCT)
        return src

    def test_jobs_auto_resolves_to_cpu_count(self):
        with tempfile.TemporaryDirectory() as d:
            src = self._write(d)
            out = os.path.join(d, "r.json")
            with mock.patch("pipeline.optimize",
                            return_value={"status": "PROVED", "cost": 1,
                                          "spec_cost": 2}), \
                 mock.patch("os.cpu_count", return_value=3):
                self.assertEqual(main([src, "--prove", "--jobs", "auto",
                                       "--json", out]), 0)
            with open(out, encoding="utf-8") as fh:
                data = json.load(fh)
            self.assertEqual(data["meta"]["jobs"], 3)

    def test_jobs_invalid_rejected(self):
        from benchmarks.spec_extract import main as m
        with tempfile.TemporaryDirectory() as d:
            src = self._write(d)
            with self.assertRaises(SystemExit):
                m([src, "--jobs", "0"])

    def test_functions_filter(self):
        with tempfile.TemporaryDirectory() as d:
            src = self._write(d)
            out = os.path.join(d, "r.json")
            self.assertEqual(main([src, "--functions", "fm, fd",
                                   "--json", out]), 0)
            with open(out, encoding="utf-8") as fh:
                data = json.load(fh)
            self.assertEqual([f["name"] for f in data["functions"]],
                             ["fm", "fd"])
            self.assertEqual(data["meta"]["functions"], ["fm", "fd"])

    def test_functions_no_match_refused(self):
        with tempfile.TemporaryDirectory() as d:
            src = self._write(d)
            self.assertEqual(main([src, "--functions", "absente"]), 2)

    def test_schema_v2_meta_fields(self):
        with tempfile.TemporaryDirectory() as d:
            src = self._write(d)
            out = os.path.join(d, "r.json")
            self.assertEqual(main([src, "--json", out]), 0)
            with open(out, encoding="utf-8") as fh:
                data = json.load(fh)
            self.assertEqual(data["schema"], "aegis_spec/2")
            for k in ("jobs", "dedup", "functions"):
                self.assertIn(k, data["meta"])


if __name__ == "__main__":
    unittest.main()
