"""Tests des adaptateurs communauté 0.6.3, sans oracles externes requis."""

import json
import os
import sys
import tempfile
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for path in (AEGIS, ROOT):
    if path not in sys.path:
        sys.path.insert(0, path)

import ai_propose
import impact
import mba
import official_db
import solver_portfolio
import source_tools
import watch
from frontend import parse_expr
from ir import prog_on_tests
from wasm_simd import parse_wasm_simd


def proved_result(expression="x & -x", width=64):
    prog, consts, n_inputs = parse_expr(expression, 1, width=width)
    return {"status": "PROVED", "prog": prog, "consts": consts,
            "lean": "theorem audit_rewrite", "spec_cost": 8, "cost": 2,
            "width": width, "n_inputs": n_inputs, "name": "f"}


class SourceToolsTest(unittest.TestCase):
    def test_c_patch_contains_proof_and_unified_diff(self):
        source = "uint64_t f(uint64_t x) {\n  return (x ^ (x & (x - 1)));\n}\n"
        with tempfile.TemporaryDirectory() as directory:
            path = os.path.join(directory, "f.c")
            output = os.path.join(directory, "f.patch")
            with open(path, "w", encoding="utf-8") as handle:
                handle.write(source)
            report = source_tools.make_patch(path, proved_result(), output)
            self.assertEqual(report["status"], "PROVED")
            with open(output, encoding="utf-8") as handle:
                patch = handle.read()
            self.assertIn("--- a/f.c", patch)
            self.assertIn("Aegis-bv PROVED", patch)
            self.assertIn("return t1;", patch)

    def test_rust_patch_and_proof_required(self):
        source = "fn f(x: u64) -> u64 {\n    x ^ (x & (x - 1))\n}\n"
        with tempfile.TemporaryDirectory() as directory:
            path = os.path.join(directory, "f.rs")
            output = os.path.join(directory, "f.patch")
            with open(path, "w", encoding="utf-8") as handle:
                handle.write(source)
            source_tools.make_patch(path, proved_result(), output)
            with open(output, encoding="utf-8") as handle:
                self.assertIn("// Aegis-bv PROVED", handle.read())
            with self.assertRaises(source_tools.PatchRefused):
                source_tools.make_patch(path, {"status": "CANDIDATE"}, output)

    def test_assumptions_and_audit_cex(self):
        suggestions = source_tools.suggest_assumptions([(0, 0), (0, 0)], 1)
        self.assertEqual(suggestions[0]["predicate"], "x != 0x0")
        prog, consts, n_inputs = parse_expr("x + 1", 1)
        other_prog, other_consts, _ = parse_expr("x + 2", 1)
        before = {"prog": prog, "consts": consts, "n_inputs": n_inputs, "width": 64}
        after = {"prog": other_prog, "consts": other_consts,
                 "n_inputs": n_inputs, "width": 64}
        report = source_tools.audit_programs(before, after, lean=False)
        self.assertEqual(report["status"], "CEX")

    def test_hot_groups_are_function_local(self):
        text = ("attributes #0 { hot }\nattributes #1 { }\n"
                "define i64 @hot_f(i64 %x) #0 {\n ret i64 %x\n}\n"
                "define i64 @cold_f(i64 %x) #1 {\n ret i64 %x\n}\n")
        self.assertEqual(source_tools.hot_function_names(text), {"hot_f"})

    def test_rust_hot_visibility_is_recognized(self):
        text = ("#[hot]\npub fn hot_f(x: u64) -> u64 { x }\n"
                "pub fn cold_f(x: u64) -> u64 { x }\n")
        self.assertEqual(source_tools.hot_function_names(text, "rust"), {"hot_f"})

    def test_single_cex_object_is_loaded(self):
        with tempfile.TemporaryDirectory() as directory:
            path = os.path.join(directory, "cex.json")
            with open(path, "w", encoding="utf-8") as handle:
                json.dump({"cex": [0, 0]}, handle)
            self.assertEqual(source_tools.load_cex(path, 1, 64), [(0,)])

    def test_fixed_width_and_simultaneous_parameter_rename(self):
        program = source_tools.program_from_source(
            "uint32_t f(uint32_t a, uint32_t x) { return a + x; }", "c")
        self.assertEqual(program["width"], 32)
        self.assertEqual(program["n_inputs"], 2)
        self.assertEqual(prog_on_tests(
            program["prog"], program["consts"], 2, [(3, 4)], 32), [7])
        with self.assertRaises(source_tools.SourceRefused):
            source_tools.program_from_source("void f(void) { }", "c")


class WasmMbaImpactTest(unittest.TestCase):
    def test_wasm_simd_add_and_swizzle(self):
        wat = "(module (func (param v128 v128) (result v128) (i32x4.add (local.get 0) (local.get 1))))"
        prog, consts, n_inputs = parse_wasm_simd(wat)
        self.assertEqual(prog[0][0], "vadd32")
        values = prog_on_tests(prog, consts, n_inputs, [(1, 2)], 128)
        self.assertEqual(values, [3])
        swizzle = "(module (func (param v128) (result v128) (i8x16.swizzle (local.get 0) (v128.const i8x16 15 14 13 12 11 10 9 8 7 6 5 4 3 2 1 0))))"
        prog, consts, n_inputs = parse_wasm_simd(swizzle)
        self.assertEqual(prog[0][0], "vpshufb")
        with self.assertRaises(ValueError):
            parse_wasm_simd(
                "(module (func (param v128) (result v128) "
                "(i32x4.add (local.get -1) (local.get 0))))")

    def test_mba_rewrite_is_oracle_checked(self):
        prog, consts, n_inputs = parse_expr("(x ^ y) + 2 * (x & y)", 2)
        with mock.patch("pipeline.symbolic_equiv_ir_status", return_value=("UNSAT", None)):
            report = mba.deobfuscate_program(prog, consts, n_inputs, lean=False)
        self.assertEqual(report["status"], "SMT_VERIFIED")
        self.assertEqual(report["rewrites"], 1)
        tests = [(0, 0), (1, 2), (0xFFFFFFFFFFFFFFFF, 3)]
        self.assertEqual(prog_on_tests(report["prog"], report["consts"], n_inputs, tests),
                         prog_on_tests(prog, consts, n_inputs, tests))

    def test_energy_and_edge_tests_require_proof(self):
        result = proved_result()
        report = impact.energy_report(result["prog"], result["consts"],
                                      result["prog"], result["consts"], 1)
        self.assertEqual(report["status"], "OK")
        self.assertFalse(report["hardware_measurement"])
        c_source = impact.edge_test_source(result, 1, language="c")
        self.assertIn("test_aegis_edges", c_source)
        with self.assertRaises(ValueError):
            impact.edge_test_source({"status": "CANDIDATE"}, 1)
        unsupported = dict(result)
        unsupported["prog"] = [("unsupported_op", 0, 1, 0, 0)]
        self.assertEqual(impact.energy_report(
            result["prog"], result["consts"], unsupported["prog"],
            unsupported["consts"], 1)["status"], "UNAVAILABLE")


class ExternalAdaptersTest(unittest.TestCase):
    def test_ai_unavailable_and_local_candidate(self):
        prog, consts, n_inputs = parse_expr("x", 1)
        report = ai_propose.propose(prog, consts, n_inputs)
        self.assertEqual(report["status"], "UNAVAILABLE")
        with tempfile.TemporaryDirectory() as directory:
            script = os.path.join(directory, "model.py")
            with open(script, "w", encoding="utf-8") as handle:
                handle.write("import sys, json; sys.stdin.read(); print(json.dumps(['x']))")
            with mock.patch("pipeline.symbolic_equiv_ir_status", return_value=("UNSAT", None)):
                report = ai_propose.propose(
                    prog, consts, n_inputs,
                    command=f"{sys.executable} {script}")
        self.assertEqual(report["status"], "OK")
        self.assertEqual(report["candidates"][0]["proof_status"], "UNPROVED")

    def test_watch_once_and_changes(self):
        with tempfile.TemporaryDirectory() as directory:
            path = os.path.join(directory, "a.ll")
            with open(path, "w", encoding="utf-8") as handle:
                handle.write("define i64 @f(i64 %x) { ret i64 %x }")
            seen = []
            result = watch.watch(directory, once=True,
                                 callback=lambda p, hot: seen.append(p) or 0)
            self.assertEqual(result, [0])
            self.assertEqual(seen, [path])
            before = watch.snapshot(directory)
            with open(path, "a", encoding="utf-8") as handle:
                handle.write("\n")
            self.assertEqual(watch.changed(before, watch.snapshot(directory)), [path])
            with mock.patch.object(watch.shutil, "which", return_value=None):
                self.assertEqual(watch.process_path("input.rs"), 2)
            failing = watch.watch(
                directory, once=True,
                callback=lambda _path, _hot: (_ for _ in ()).throw(RuntimeError("boom")))
            self.assertEqual(failing, [2])

    def test_official_pack_is_not_invented(self):
        with mock.patch.dict(os.environ, {}, clear=True):
            with self.assertRaises(official_db.OfficialPackUnavailable):
                official_db.official_pack_path()
        with mock.patch("lean_library.sync_lean_db", return_value=(0, 0, "x")) as sync:
            with mock.patch.dict(os.environ, {"AEGIS_OFFICIAL_DB_PATH": __file__}):
                official_db.sync_official_db()
            self.assertTrue(sync.call_args.kwargs["require_proved"])

    def test_cnf_budget_and_incomplete_model(self):
        prog, consts, n_inputs = parse_expr("x + 0", 1, width=8)
        cnf, inputs = solver_portfolio.encode_equivalence(prog, prog, consts, n_inputs, width=8)
        self.assertGreater(cnf.variables, 0)
        self.assertIsNone(solver_portfolio._cex({"model": {}}, inputs, 8))
        with mock.patch.dict(os.environ, {"AEGIS_SMT_PORTFOLIO": "1"}):
            with mock.patch.object(solver_portfolio, "race", return_value={"status": "UNAVAILABLE"}):
                self.assertEqual(solver_portfolio.equivalence(prog, prog, consts, n_inputs, width=8),
                                 ("UNAVAILABLE", None))

    def test_sat_model_is_checked_against_ir(self):
        prog, consts, n_inputs = parse_expr("x + 0", 1, width=8)
        _cnf, inputs = solver_portfolio.encode_equivalence(
            prog, prog, consts, n_inputs, width=8)
        model = {variable: False for bits in inputs for variable in bits}
        with mock.patch.dict(os.environ, {"AEGIS_SMT_PORTFOLIO": "1"}):
            with mock.patch.object(
                    solver_portfolio, "race",
                    return_value={"status": "SAT", "model": model}):
                self.assertEqual(
                    solver_portfolio.equivalence(
                        prog, prog, consts, n_inputs, width=8),
                    ("UNAVAILABLE", None))
            with mock.patch.object(
                    solver_portfolio, "race",
                    return_value={"status": "SAT", "model": {}}):
                self.assertEqual(
                    solver_portfolio.equivalence(
                        prog, prog, consts, n_inputs, width=8),
                    ("UNAVAILABLE", None))


if __name__ == "__main__":
    unittest.main()
