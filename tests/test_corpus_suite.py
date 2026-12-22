import json
import os
import sys
import tempfile
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from benchmarks import corpus_suite


class TestCorpusSuite(unittest.TestCase):
    def test_summary_does_not_turn_unproven_into_regression(self):
        rows = [
            {"reason": None, "blocks": 2, "proven_blocks": 1,
             "regression_blocks": 0},
            {"reason": "boucle", "blocks": 1, "proven_blocks": 0,
             "regression_blocks": 0},
            {"reason": None, "blocks": 1, "proven_blocks": 1,
             "regression_blocks": 1},
        ]
        summary = corpus_suite.summarize_functions(rows)
        self.assertEqual(summary["functions"], 3)
        self.assertEqual(summary["blocks"], 4)
        self.assertEqual(summary["proven_blocks"], 2)
        self.assertEqual(summary["unproven_blocks"], 2)
        self.assertEqual(summary["regression_blocks"], 1)
        self.assertEqual(summary["proof_rate"], 0.5)

    def test_benchmark_comparison_requires_both_measurements(self):
        baseline = {"kernels": [
            {"name": "crc32", "median_ns": 100},
            {"name": "only_before", "median_ns": 50},
        ]}
        candidate = {"kernels": [
            {"name": "crc32", "median_ns": 80},
            {"name": "only_after", "median_ns": 40},
        ]}
        comparison = corpus_suite.compare_benchmarks(baseline, candidate)
        crc = next(row for row in comparison["kernels"]
                   if row["name"] == "crc32")
        self.assertEqual(crc["gain_ns"], 20)
        self.assertFalse(crc["regression"])
        missing = next(row for row in comparison["kernels"]
                       if row["name"] == "only_before")
        self.assertIsNone(missing["gain_ns"])
        self.assertEqual(missing["status"], "MISSING_MEASUREMENT")
        self.assertEqual(comparison["measured_kernels"], 1)

    def test_only_frontend_candidates_are_proved(self):
        source = """define i64 @f(i64 %x) {\nentry:\n  %a = add i64 %x, 1\n  ret i64 %a\n}\n"""
        entries = [
            {"name": "rejected", "reason": "boucle", "blocks": [{"index": 0}]},
            {"name": "candidate", "reason": None, "blocks": [{"index": 0}]},
        ]
        with tempfile.TemporaryDirectory() as directory:
            ll = os.path.join(directory, "simple.ll")
            with open(ll, "w", encoding="utf-8") as handle:
                handle.write(source)
            with mock.patch("benchmarks.spec_extract.extract_text",
                            return_value=entries), \
                    mock.patch("benchmarks.spec_extract.run_prove",
                               return_value=[{"status": "PROVED"}]) as prove:
                rows = corpus_suite.collect_corpus([ll], prove=True)
        self.assertEqual(prove.call_count, 1)
        self.assertEqual(prove.call_args.args[1], "candidate")
        self.assertEqual(rows[0]["results"], [])
        self.assertEqual(rows[1]["proven_blocks"], 1)

    def test_cli_reports_unavailable_ns_without_inventing_gain(self):
        source = """define i64 @f(i64 %x) {\nentry:\n  %a = add i64 %x, 1\n  ret i64 %a\n}\n"""
        with tempfile.TemporaryDirectory() as directory:
            ll = os.path.join(directory, "simple.ll")
            with open(ll, "w", encoding="utf-8") as handle:
                handle.write(source)
            output = os.path.join(directory, "report.json")
            status = corpus_suite.main(["--corpus", ll, "--json", output])
            self.assertEqual(status, 0)
            with open(output, encoding="utf-8") as handle:
                report = json.load(handle)
            self.assertEqual(report["schema"], corpus_suite.SCHEMA)
            self.assertEqual(report["benchmark"]["status"], "UNAVAILABLE")
            self.assertEqual(report["corpus"]["functions"], 1)
            self.assertIsNone(report["corpus"]["proof_rate"])


if __name__ == "__main__":
    unittest.main()
