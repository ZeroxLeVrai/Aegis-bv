"""Tests 0.5.5 — extracteur SPEC acyclique (benchmarks/spec_extract.py).

Garanties testées : classification fail-closed par fonction (boucle,
mémoire, appel — rejets explicites jamais masqués), extraction de blocs
purs sur le subset acyclique (icmp ne du 0.5.4, select), et rapport
Markdown avec rejets inclus. Aucun oracle requis : classification
frontend seule.
"""
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (ROOT, os.path.join(ROOT, "aegis_bv")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from benchmarks.spec_extract import (classify_function, extract_text,
                                     report_md, summarize, tracker)  # noqa: E402

CORPUS = """\
define i64 @clamp_ne(i64 %x, i64 %y) {
entry:
  %c = icmp ne i64 %x, %y
  %t = add i64 %x, 5
  %r = select i1 %c, i64 %t, i64 %y
  ret i64 %r
}

define i64 @sum_loop(i64 %n) {
entry:
  br label %loop
loop:
  %i = phi i64 [0, %entry], [%i2, %loop]
  %i2 = add i64 %i, 1
  %c = icmp ult i64 %i2, %n
  br i1 %c, label %loop, label %exit
exit:
  ret i64 %i2
}

define i64 @read_arr(ptr %p) {
entry:
  %v = load i64, ptr %p
  %r = add i64 %v, 1
  ret i64 %r
}

define i64 @caller(i64 %x) {
entry:
  %r = call i64 @clamp_ne(i64 %x, i64 3)
  ret i64 %r
}
"""


class TestSpecExtract(unittest.TestCase):
    def setUp(self):
        self.funcs = extract_text(CORPUS, "kernel.ll")
        self.by = {f["name"]: f for f in self.funcs}

    def test_acyclic_diamond_extracted(self):
        f = self.by["clamp_ne"]
        self.assertIsNone(f["reason"])
        self.assertEqual(len(f["blocks"]), 1)
        self.assertEqual(f["blocks"][0]["n_inputs"], 2)
        self.assertEqual(f["file"], "kernel.ll")
        self.assertGreater(f["line"], 0)

    def test_loop_rejected_explicitly(self):
        self.assertEqual(self.by["sum_loop"]["reason"], "boucle")
        self.assertEqual(self.by["sum_loop"]["blocks"], [])

    def test_memory_rejected_explicitly(self):
        self.assertEqual(self.by["read_arr"]["reason"], "mémoire")

    def test_call_rejected_explicitly(self):
        self.assertEqual(self.by["caller"]["reason"], "appel")

    def test_classify_priority_and_scope(self):
        self.assertEqual(classify_function("%v = load i64, ptr %p\n"),
                         "mémoire")
        self.assertEqual(classify_function("x:\nbr label %x\n"), "boucle")
        self.assertEqual(
            classify_function("%v = call i64 @f(i64 1)\n"), "appel")
        self.assertIsNone(
            classify_function("%r = icmp ne i64 %a, %b\n"))

    def test_summary_counts_rejections(self):
        s = summarize(self.funcs)
        self.assertEqual(s["total_functions"], 4)
        self.assertEqual(s["frontend_ok"], 1)
        self.assertEqual(s["rejected"], 3)
        self.assertEqual(s["blocks"], 1)
        self.assertIn("boucle", s["reject_reasons"])
        self.assertIn("mémoire", s["reject_reasons"])
        self.assertIn("appel", s["reject_reasons"])

    def test_report_includes_rejections_not_masked(self):
        md = report_md(self.funcs, "meta test")
        for needle in ("boucle", "mémoire", "appel", "sum_loop",
                       "read_arr", "caller", "kernel.ll:"):
            self.assertIn(needle, md)
        self.assertIn("Périmètre fail-closed", md)

    def test_tracker_aggregates_refusals_by_reason(self):
        t = tracker(self.funcs)
        self.assertEqual(t["boucle"]["count"], 1)
        self.assertEqual(t["boucle"]["functions"], ["sum_loop"])
        self.assertEqual(t["mémoire"]["count"], 1)
        self.assertEqual(t["mémoire"]["functions"], ["read_arr"])
        self.assertEqual(t["appel"]["count"], 1)
        self.assertEqual(t["appel"]["functions"], ["caller"])
        self.assertNotIn("frontend", t)

    def test_tracker_excludes_proven_candidates(self):
        t = tracker(self.funcs)
        for f in self.funcs:
            if f["name"] == "clamp_ne":
                self.assertNotIn("clamp_ne",
                                 sum((e["functions"] for e in t.values()),
                                     []))

    def test_tracker_flags_candidate_without_pure_block(self):
        corps = CORPUS + """\\
define i64 @const_only() {
entry:
  ret i64 5
}
"""
        funcs = extract_text(corps, "kernel.ll")
        t = tracker(funcs)
        self.assertIn("frontend", t)
        self.assertEqual(t["frontend"]["functions"], ["const_only"])

    def test_tracker_filters_skip_noise_for_rejected_functions(self):
        # 0.5.6 — les causes de skip du frontend d'une fonction DÉJÀ
        # rejetée à la classification sont du bruit (conséquence du
        # rejet, ex. load → « instruction hors sous-ensemble ») : la
        # cause racine est la raison de classification, déjà affichée.
        funcs = extract_text(CORPUS, "kernel.ll")
        for f in funcs:
            if f["reason"] is not None:
                f["skips"].append({"reason": "instruction LLVM hors "
                                             "sous-ensemble"})
        t = tracker(funcs)
        for r in ("boucle", "mémoire", "appel"):
            self.assertEqual(t[r]["skip_reasons"], [],
                             f"bruit de skip filtré pour {r}")
        # En revanche, les skips d'une candidate restent la cause
        # affichée (raison « frontend »).
        corps = CORPUS + """\\
define i64 @const_only() {
entry:
  ret i64 5
}
"""
        funcs2 = extract_text(corps, "kernel.ll")
        for f in funcs2:
            if f["reason"] is None and not f["blocks"]:
                f["skips"].append({"reason": "instruction LLVM hors "
                                             "sous-ensemble"})
        t2 = tracker(funcs2)
        self.assertEqual(t2["frontend"]["skip_reasons"],
                         ["instruction LLVM hors sous-ensemble"])

    def test_report_has_tracker_section(self):
        md = report_md(self.funcs, "meta test")
        self.assertIn("Traqueur de refus", md)
        self.assertIn("| boucle | 1 | `sum_loop` |", md)
        self.assertIn("non planifiée", md)


if __name__ == "__main__":
    unittest.main()


class TestSpecOutputs(unittest.TestCase):
    """0.5.6 — sorties versionnées : schéma JSON, CSV, SARIF, --out-dir."""

    def setUp(self):
        self.funcs = extract_text(CORPUS, "kernel.ll")

    def test_json_schema_versioned(self):
        import json
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            from benchmarks.spec_extract import main
            src = os.path.join(tmp, "t.ll")
            with open(src, "w") as fh:
                fh.write(CORPUS)
            out = os.path.join(tmp, "r.json")
            self.assertEqual(main([src, "--json", out]), 0)
            with open(out, encoding="utf-8") as fh:
                data = json.load(fh)
            self.assertEqual(data["schema"], "aegis_spec/2")
            self.assertIn("tracker", data)
            self.assertIn("functions", data)

    def test_report_csv(self):
        from benchmarks.spec_extract import report_csv
        csv = report_csv(self.funcs)
        lines = csv.strip().splitlines()
        self.assertEqual(
            lines[0],
            "fonction,fichier,ligne,rejet,blocs_purs,blocs_prouves,couts")
        self.assertIn("sum_loop,kernel.ll,", csv)
        self.assertIn(",boucle,", csv)

    def test_report_sarif(self):
        import json as _json
        from benchmarks.spec_extract import report_sarif
        sarif = _json.loads(report_sarif(self.funcs, "0.5.6-test"))
        self.assertEqual(sarif["version"], "2.1.0")
        run = sarif["runs"][0]
        self.assertEqual(run["tool"]["driver"]["name"], "Aegis-bv")
        rules = {r["id"] for r in run["tool"]["driver"]["rules"]}
        self.assertIn("boucle", rules)
        ids = {r["ruleId"] for r in run["results"]}
        self.assertEqual(ids, rules)
        for r in run["results"]:
            self.assertEqual(r["level"], "warning")
            self.assertTrue(r["message"]["text"])
            self.assertTrue(r["locations"][0]["physicalLocation"]
                            ["artifactLocation"]["uri"])

    def test_out_dir_groups_deliverables(self):
        import tempfile
        from benchmarks.spec_extract import main
        with tempfile.TemporaryDirectory() as tmp:
            src = os.path.join(tmp, "t.ll")
            with open(src, "w") as fh:
                fh.write(CORPUS)
            out_dir = os.path.join(tmp, "livrables")
            self.assertEqual(
                main([src, "--out-dir", out_dir,
                      "--format", "csv", "sarif"]), 0)
            for name in ("report.md", "report.json", "report.csv",
                         "report.sarif"):
                self.assertTrue(os.path.exists(os.path.join(out_dir, name)),
                                name)
