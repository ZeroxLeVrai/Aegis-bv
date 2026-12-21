"""Tests for bounded, reproducible benchmark budgets."""
import json
import os
import sys
import tempfile
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from aegis_bv import bench_compare  # noqa: E402


class TestBenchmarkBudgets(unittest.TestCase):
    def test_two_input_smt_budget_is_capped_per_run(self):
        entry = next(row for row in bench_compare.PANEL
                     if row[0] == "avg_floor")
        observed = {}

        def fake_optimize(*args, **kwargs):
            observed["budget"] = kwargs["smt_time_budget"]
            return {
                "status": "CANDIDATE", "cost": 4, "stage": "egraph",
                "prog": [("add", 0, 1, 0, 0)], "consts": [0, 1],
            }

        with mock.patch.object(bench_compare, "optimize",
                               side_effect=fake_optimize):
            bench_compare.bench_one(entry, 1, 2, False, 1000, 30)
        self.assertEqual(observed["budget"], 5)

    def test_json_version_uses_package_version(self):
        entry = next(row for row in bench_compare.PANEL if row[0] == "mul73")
        row = {"name": "mul73", "spec_cost": 5, "cost": 4,
               "median_s": 0.1, "statuses": ["CANDIDATE"]}
        with tempfile.TemporaryDirectory() as td:
            path = os.path.join(td, "bench.json")
            with mock.patch.object(bench_compare, "PANEL", [entry]), \
                 mock.patch.object(bench_compare, "bench_one", return_value=row), \
                 mock.patch.object(bench_compare, "metadata", return_value={}):
                code = bench_compare.main(
                    ["--only", "mul73", "--runs", "1", "--json", path])
            self.assertEqual(code, 0)
            with open(path) as handle:
                payload = json.load(handle)
        self.assertEqual(payload["version"],
                         f"aegis-bv-{bench_compare.__version__}")

    def test_single_input_keeps_requested_smt_budget(self):
        entry = next(row for row in bench_compare.PANEL if row[0] == "mul73")
        observed = {}

        def fake_optimize(*args, **kwargs):
            observed["budget"] = kwargs["smt_time_budget"]
            return {
                "status": "CANDIDATE", "cost": 3, "stage": "constmul",
                "prog": [("add", 0, 0, 0, 0)], "consts": [0, 1],
            }

        with mock.patch.object(bench_compare, "optimize",
                               side_effect=fake_optimize):
            bench_compare.bench_one(entry, 1, 2, False, 1000, 30)
        self.assertEqual(observed["budget"], 30)


if __name__ == "__main__":
    unittest.main()
