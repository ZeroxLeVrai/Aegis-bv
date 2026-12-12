import os
import tempfile
import unittest


class TestPhase23Features(unittest.TestCase):
    def test_sqlite_cache_round_trip(self):
        import cache
        old = os.environ.get("AEGIS_CACHE")
        with tempfile.TemporaryDirectory() as td:
            path = os.path.join(td, "verified.sqlite3")
            os.environ["AEGIS_CACHE"] = path
            cache.clear()
            fp = "012345"
            entry = {"cost": 4, "prog": [["add", 0, 1, 0, 0]],
                     "consts": [0, 1], "n_inputs": 1}
            cache.store(fp, entry)
            self.assertEqual(cache._load()[fp]["cost"], 4)
            cache.clear()
        if old is None:
            os.environ.pop("AEGIS_CACHE", None)
        else:
            os.environ["AEGIS_CACHE"] = old

    def test_frontend_scalar_conversion_and_freeze(self):
        import sys
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(__file__)),
                                        "aegis_bv"))
        from frontend import parse_ll
        text = (
            "define i64 @f(i32 noundef %x) {\n"
            "entry:\n"
            "  %z = zext i32 %x to i64\n"
            "  %f = freeze i64 poison\n"
            "  %y = add i64 %z, %f\n"
            "  ret i64 %y\n"
            "}\n")
        prog, consts, n_inputs = parse_ll(text)
        self.assertEqual(n_inputs, 1)
        self.assertTrue(prog)
        self.assertTrue(all(op in ("add", "sub", "mul", "and", "or", "xor")
                            for op, *_ in prog))

    def test_vector_and_modern_attributes_accepted(self):
        import sys
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(__file__)),
                                        "aegis_bv"))
        from frontend import parse_ll
        text = (
            "define <8 x i32> @f(<8 x i32> noundef %x) {\n"
            "  %y = add <8 x i32> %x, %x\n"
            "  ret <8 x i32> %y\n"
            "}\n")
        prog, consts, n_inputs = parse_ll(text)
        self.assertEqual(n_inputs, 1)
        self.assertTrue(prog)

    def test_slicer_supports_six_inputs(self):
        from slicer import slice_prog
        prog = []
        n_base = 6
        for i in range(3):
            prog.append(("add", i, (i + 1) % 6,
                         0, 0))
        slices = slice_prog(prog, [0, 1], 6, max_ops=10, max_inputs=6)
        self.assertTrue(slices)
        self.assertLessEqual(slices[0]["n_inputs"], 6)

    def test_constant_time_rejects_division(self):
        import sys
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(__file__)),
                                        "aegis_bv"))
        from pipeline import optimize
        res = optimize([("udiv", 0, 1, 0, 0)], [0, 1], 2,
                       use_cache=False, lean="defer", constant_time=True,
                       verbose=False)
        self.assertEqual(res["status"], "FAILED")

    def test_polymorphic_lean_contains_forall_width(self):
        from lean_judge import build_polymorphic_lean
        code = build_polymorphic_lean(
            "phase23_generic", "(x + 1)", "(x + 1)", 1)
        self.assertIn("(w : Nat)", code)
        self.assertIn("BitVec w", code)


if __name__ == "__main__":
    unittest.main()
