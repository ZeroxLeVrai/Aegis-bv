"""Tests de la passe amont 0.6.4, sans Lean ni Bitwuzla requis."""

import os
import random
import sys
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import pipeline  # noqa: E402
from frontend import parse_ll, scan_ll_blocks  # noqa: E402
from ir import (prog_cost, prog_on_tests, prog_on_tests_generic,
                prog_to_lean, validate_regs)  # noqa: E402
from slicer import rewrite_ll_blocks  # noqa: E402
from upstream import (noalias_readonly_load_aliases,  # noqa: E402
                      noalias_readonly_load_types,  # noqa: E402
                      reduce_polynomial_program)

MASK = (1 << 64) - 1

LOAD_LL = """define i64 @f(ptr noalias readonly %data, i64 %x) {
entry:
  %p = getelementptr inbounds i8, ptr %data, i64 4
  %v = load i64, ptr %p, align 8
  %a = add i64 %v, %x
  %r = mul i64 %a, 2
  ret i64 %r
}
"""

REWRITE_LL = """define i64 @f(ptr noalias readonly %data, i64 %x) {
entry:
  %p = getelementptr inbounds i8, ptr %data, i64 4
  %v = load i64, ptr %p, align 8
  %a = add i64 %v, %x
  %r = add i64 %a, 0
  ret i64 %r
}
"""

SYMBOLIC_LOAD_LL = """define i64 @f(ptr noalias readonly %data, i64 %i, i64 %x) {
entry:
  %p = getelementptr inbounds i8, ptr %data, i64 %i
  %v = load i64, ptr %p, align 8
  %q = getelementptr inbounds i8, ptr %data, i64 %i
  %w = load i64, ptr %q, align 8
  %s = add i64 %v, %w
  %r = add i64 %s, %x
  ret i64 %r
}
"""


class TestNoaliasLift064(unittest.TestCase):
    def test_load_becomes_typed_fresh_input(self):
        self.assertEqual(noalias_readonly_load_types(LOAD_LL),
                         {"f": {"v": "i64"}})
        blocks, skipped = scan_ll_blocks(LOAD_LL)
        self.assertEqual(skipped, [])
        self.assertEqual(len(blocks), 1)
        block = blocks[0]
        self.assertEqual(block["memory_lifted"], ["v"])
        self.assertEqual(block["n_inputs"], 2)
        tests = [(11, 7), (0, MASK), (MASK, 1)]
        got = prog_on_tests(block["prog"], block["consts"], 2, tests)
        want = [((v + x) * 2) & MASK for v, x in tests]
        self.assertEqual(got, want)

    def test_rewrite_keeps_the_original_load(self):
        blocks, _ = scan_ll_blocks(REWRITE_LL)
        self.assertEqual(len(blocks), 1)
        block = blocks[0]
        reduced = reduce_polynomial_program(
            block["prog"], block["consts"], block["n_inputs"])
        self.assertIsNotNone(reduced)
        prog, consts, _report = reduced
        new_text, rewritten = rewrite_ll_blocks(
            REWRITE_LL,
            {(block["func"], block["index"]): {
                "prog": prog, "consts": consts,
                "n_inputs": block["n_inputs"]}},
            blocks=blocks)
        self.assertEqual(rewritten, [("f", 0)])
        self.assertIn("%v = load i64, ptr %p", new_text)
        self.assertIn("%r = add i64 %v, %x", new_text)
        self.assertNotIn("%a =", new_text)

    def test_unsafe_memory_forms_stay_refused(self):
        cases = {
            "plain": LOAD_LL.replace("ptr noalias readonly", "ptr"),
            "volatile": LOAD_LL.replace("load i64", "volatile load i64"),
            "dynamic": LOAD_LL.replace("i64 4", "i64 %missing"),
            "store": LOAD_LL.replace(
                "  %a =", "  store i64 %x, ptr %data\n  %a ="),
        }
        for name, text in cases.items():
            with self.subTest(name=name):
                self.assertEqual(noalias_readonly_load_types(text), {})
                _blocks, _skipped = scan_ll_blocks(text)
                self.assertFalse(any("memory_lifted" in b for b in _blocks))

    def test_symbolic_same_address_shares_one_fresh_input(self):
        self.assertEqual(noalias_readonly_load_aliases(SYMBOLIC_LOAD_LL),
                         {"f": {"entry": {"w": "v"}}})
        blocks, skipped = scan_ll_blocks(SYMBOLIC_LOAD_LL)
        self.assertEqual(skipped, [])
        self.assertEqual(len(blocks), 1)
        block = blocks[0]
        self.assertEqual(block["inputs"], ["v", "x"])
        self.assertEqual(block["n_inputs"], 2)
        self.assertEqual(block["memory_lifted"], ["v"])
        tests = [(11, 7), (0, MASK), (MASK, 1)]
        got = prog_on_tests(block["prog"], block["consts"], 2, tests)
        want = [(2 * v + x) & MASK for v, x in tests]
        self.assertEqual(got, want)
        new_text, rewritten = rewrite_ll_blocks(
            SYMBOLIC_LOAD_LL,
            {("f", 0): {"prog": block["prog"],
                        "consts": block["consts"],
                        "n_inputs": block["n_inputs"]}},
            blocks=blocks)
        self.assertEqual(rewritten, [("f", 0)])
        self.assertIn("%v = load i64, ptr %p", new_text)
        self.assertIn("%w = load i64, ptr %q", new_text)

    def test_symbolic_different_addresses_do_not_alias(self):
        text = SYMBOLIC_LOAD_LL.replace(
            "ptr %data, i64 %i\n  %w", "ptr %data, i64 9\n  %w")
        self.assertEqual(noalias_readonly_load_aliases(text), {})
        blocks, _ = scan_ll_blocks(text)
        self.assertEqual(len(blocks), 1)
        self.assertEqual(blocks[0]["n_inputs"], 3)
        self.assertEqual(blocks[0]["inputs"], ["v", "w", "x"])

    def test_alias_requires_same_type_and_same_block(self):
        different_type = SYMBOLIC_LOAD_LL.replace(
            "%w = load i64", "%w = load i32")
        self.assertEqual(noalias_readonly_load_aliases(different_type), {})
        cross_block = """define i64 @f(ptr noalias readonly %data, i64 %i, i1 %c) {
entry:
  %p = getelementptr inbounds i8, ptr %data, i64 %i
  %v = load i64, ptr %p
  br i1 %c, label %then, label %else
then:
  %q = getelementptr inbounds i8, ptr %data, i64 %i
  %w = load i64, ptr %q
  ret i64 %w
else:
  ret i64 %v
}
"""
        self.assertEqual(noalias_readonly_load_aliases(cross_block), {})

    def test_upstream_opt_out(self):
        with mock.patch.dict(os.environ, {"AEGIS_UPSTREAM": "0"}):
            blocks, _ = scan_ll_blocks(LOAD_LL)
        self.assertFalse(any("memory_lifted" in b for b in blocks))


class TestPolynomial064(unittest.TestCase):
    def assert_equivalent(self, original, consts, reduced, n_inputs=1,
                          width=64):
        new_prog, new_consts, _report = reduced
        validate_regs(new_prog, new_consts, n_inputs)
        rng = random.Random(0x064)
        tests = [tuple(0 for _ in range(n_inputs)),
                 tuple((1 << width) - 1 for _ in range(n_inputs))]
        tests += [tuple(rng.getrandbits(width) for _ in range(n_inputs))
                  for _ in range(32)]
        self.assertEqual(
            prog_on_tests_generic(original, consts, n_inputs, tests, width),
            prog_on_tests(new_prog, new_consts, n_inputs, tests, width))
        self.assertLess(prog_cost(new_prog), prog_cost(original))

    def test_horner_and_modular_reassociation(self):
        consts = [0, 1, 3, 5, 2, 7]
        horner = [("mul", 0, 3, 0, 0), ("add", 7, 4, 0, 0),
                  ("mul", 8, 5, 0, 0), ("add", 9, 6, 0, 0)]
        reduced = reduce_polynomial_program(horner, consts, 1)
        self.assertIsNotNone(reduced)
        self.assert_equivalent(horner, consts, reduced)

        chain = [("mul", 0, 3, 0, 0), ("mul", 5, 4, 0, 0)]
        reduced = reduce_polynomial_program(chain, [0, 1, 3, 5], 1)
        self.assertIsNotNone(reduced)
        self.assert_equivalent(chain, [0, 1, 3, 5], reduced)

    def test_random_differential_arithmetic_and_barriers(self):
        for seed in range(150):
            rng = random.Random(seed)
            n_inputs = rng.choice((1, 2))
            consts = [0, 1, 2, 3, 5, 7]
            n_base = n_inputs + len(consts)
            prog = []
            for _ in range(rng.randrange(2, 9)):
                op = rng.choice(("add", "sub", "mul", "xor", "and"))
                prog.append((op, rng.randrange(n_base + len(prog)),
                             rng.randrange(n_base + len(prog)), 0, 0))
            validate_regs(prog, consts, n_inputs)
            reduced = reduce_polynomial_program(prog, consts, n_inputs)
            if reduced is not None:
                self.assert_equivalent(prog, consts, reduced, n_inputs)

    def test_fmix64_bit_mixer_is_not_approximated(self):
        text = """define i64 @fmix64(i64 %k) {
entry:
  %shr1 = lshr i64 %k, 33
  %xor1 = xor i64 %k, %shr1
  %mul1 = mul i64 %xor1, -4132994306676758123
  %shr2 = lshr i64 %mul1, 33
  %xor2 = xor i64 %mul1, %shr2
  %mul2 = mul i64 %xor2, -4306751008994232306
  %shr3 = lshr i64 %mul2, 33
  %res = xor i64 %mul2, %shr3
  ret i64 %res
}
"""
        prog, consts, n_inputs = parse_ll(text)
        self.assertIsNone(reduce_polynomial_program(prog, consts, n_inputs))

    def test_pipeline_poly_keeps_original_target(self):
        spec = [("mul", 0, 3, 0, 0), ("add", 7, 4, 0, 0),
                ("mul", 8, 5, 0, 0), ("add", 9, 6, 0, 0)]
        consts = [0, 1, 3, 5, 2, 7]
        with mock.patch.object(pipeline, "optimize_ir", return_value=None), \
             mock.patch.object(pipeline.const_mul, "synthesize",
                               return_value=None), \
             mock.patch.object(pipeline.const_div, "synthesize",
                               return_value=None), \
             mock.patch("nonlin_synth.synthesize", return_value=None), \
             mock.patch.object(pipeline.engine, "compile_engine",
                               return_value=None), \
             mock.patch.object(pipeline.engine, "run_engine",
                               return_value=(None, 0,
                                             "EXHAUSTED_NO_CANDIDATE")), \
             mock.patch.object(pipeline, "synthesize_with_consts",
                               return_value=(None, None, None, "NO_SMT")), \
             mock.patch.object(pipeline, "verify_candidate",
                               return_value=(True, None)):
            result = pipeline.optimize(
                spec, consts, 1, use_cache=False, lean="defer", race=False,
                verbose=False, max_cost=6, smt_instrs=2)
        self.assertEqual(result["status"], "CANDIDATE")
        self.assertEqual(result["stage"], "poly")
        self.assertEqual(result["targ_lean"],
                         prog_to_lean(spec, consts, 1, None, 64))


class TestRoadmap064(unittest.TestCase):
    def test_title_and_planned_markers(self):
        with open(os.path.join(ROOT, "docs", "ROADMAP-0.6.4.md"),
                  encoding="utf-8") as handle:
            text = handle.read()
        self.assertTrue(text.startswith("# 0.6.4\n"))
        self.assertIn("SIMD massif", text)
        self.assertIn("Coût micro-architectural", text)
        self.assertIn("Bases de Gröbner", text)
        self.assertGreaterEqual(text.count("PLANNED"), 4)


if __name__ == "__main__":
    unittest.main()
