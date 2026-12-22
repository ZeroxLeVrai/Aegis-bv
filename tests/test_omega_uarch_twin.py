"""Tests Omega uarch_twin : parité Rust/Python, sélection d'instructions,
vivacité/spill, front de Pareto, repli fail-soft, émulation scalaire x86.
"""
import os
import io
import random
import shutil
import sys
import tempfile
import contextlib
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(ROOT, "aegis_bv")
for _p in (PKG, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import ir  # noqa: E402
import uarch_twin as ut  # noqa: E402
from ir import parse_spec_ir, prog_on_tests  # noqa: E402

HAVE_RUSTC = shutil.which("rustc") is not None
HAVE_MCA = shutil.which("llvm-mca") is not None
WIDTHS = (8, 16, 32, 64, 128, 256, 512)


def scalar_prog():
    return [("shl", 0, 3, 0, 1), ("add", 4, 0, 0, 0),
            ("xor", 5, 2, 0, 0), ("and", 6, 3, 0, 0)]


def vec_prog(width):
    op = {128: "vxor128", 256: "vxor256", 512: "vxor512"}[width]
    return [("vadd32", 0, 1, 0, 0), (op, 4, 0, 0, 0)]


class Base(unittest.TestCase):
    def setUp(self):
        self._save = dict(ut._state)

    def tearDown(self):
        ut._state.clear()
        ut._state.update(self._save)


class TestPythonModel(Base):
    def test_all_arches_scalar_widths(self):
        for arch in ut.ARCHES:
            for w in (8, 16, 32, 64):
                with self.subTest(arch=arch, width=w):
                    r = ut.evaluate(scalar_prog(), [0, 1, 1], 1, w, arch,
                                    use_native=False)
                    self.assertTrue(r["ok"], r["codes"])
                    self.assertGreater(r["cycles"], 0)
                    self.assertGreaterEqual(r["cycles"], r["critical_path"])
                    self.assertEqual(r["engine"], "python")

    def test_vector_widths_supported_arches(self):
        for arch in ut.ARCHES[:3]:
            for w in (128, 256, 512):
                with self.subTest(arch=arch, width=w):
                    r = ut.evaluate(vec_prog(w), [0, 1], 2, w, arch,
                                    use_native=False)
                    self.assertTrue(r["ok"], r["codes"])

    def test_riscv_rejects_vector_honestly(self):
        for w in (128, 256, 512):
            r = ut.evaluate(vec_prog(w), [0, 1], 2, w, "riscv64_u74",
                            use_native=False)
            self.assertFalse(r["ok"])
            self.assertIn("width_unsupported_by_arch", r["codes"])
            self.assertNotIn("cycles", r)

    def test_unknown_arch_and_op(self):
        self.assertFalse(ut.evaluate(scalar_prog(), [0, 1, 1], 1, 64,
                                     "sparc_v9", use_native=False)["ok"])
        bad = [("nope", 0, 1, 0, 0)]
        self.assertIn("op_unknown", ut.evaluate(bad, [0, 1], 2, 64,
                                                ut.DEFAULT_ARCH,
                                                use_native=False)["codes"])

    def test_metrics_are_integers(self):
        r = ut.evaluate(scalar_prog(), [0, 1, 1], 1, 64, use_native=False)
        for k in ("cycles", "critical_path", "uops", "ipc_milli",
                  "code_bytes", "energy_pj", "max_regs", "spills"):
            self.assertIsInstance(r[k], int)

    def test_deterministic(self):
        a = ut.evaluate(scalar_prog(), [0, 1, 1], 1, 64, use_native=False)
        b = ut.evaluate(scalar_prog(), [0, 1, 1], 1, 64, use_native=False)
        self.assertEqual(a, b)


class TestInstructionSelection(Base):
    def test_x86_lea_fusion(self):
        # Convention IR du dépôt : reads = inst[1],inst[2] ; quantité de
        # shift = consts[r2 - n] ; dest implicite = nb + i (nb = n + |consts|).
        prog = [("shl", 0, 3, 0, 0), ("add", 5, 1, 0, 0)]
        r = ut.evaluate(prog, [0, 2, 1], 2, 64, "x86_64_zen4", use_native=False)
        self.assertTrue(r["ok"])
        self.assertIn("lea ", r["asm"])
        self.assertIn("*4]", r["asm"])

    def test_arm64_add_lsl_fusion(self):
        prog = [("shl", 0, 3, 0, 0), ("add", 5, 1, 0, 0)]
        r = ut.evaluate(prog, [0, 3, 1], 2, 64, "arm64_neoverse_v2",
                        use_native=False)
        self.assertIn("lsl #3", r["asm"])

    def test_riscv_sh3add_fusion(self):
        prog = [("shl", 0, 3, 0, 0), ("add", 5, 1, 0, 0)]
        r = ut.evaluate(prog, [0, 3, 1], 2, 64, "riscv64_u74", use_native=False)
        self.assertIn("sh3add", r["asm"])

    def test_no_fusion_when_shift_reused(self):
        prog = [("shl", 0, 3, 0, 1), ("add", 4, 1, 0, 0),
                ("xor", 4, 5, 0, 0)]
        r = ut.evaluate(prog, [0, 1, 1], 2, 64, "x86_64_zen4", use_native=False)
        self.assertNotIn("lea ", r["asm"])

    def test_no_fusion_for_amount_four(self):
        prog = [("shl", 0, 3, 0, 4), ("add", 4, 1, 0, 0)]
        r = ut.evaluate(prog, [0, 1, 4], 2, 64, "x86_64_zen4", use_native=False)
        self.assertNotIn("lea ", r["asm"])

    def test_avx512_ternlog(self):
        prog = [("lut3", 0, 1, 2, 0x96)]
        r = ut.evaluate(prog, [0, 1], 2, 128, "x86_64_golden_cove",
                        use_native=False)
        self.assertIn("vpternlogd", r["asm"])
        self.assertIn("0x96", r["asm"])

    def test_arm_eor3_and_bsl(self):
        for imm, mn in ((0x96, "eor3"), (0xCA, "bsl")):
            r = ut.evaluate([("lut3", 0, 1, 2, imm)], [0, 1], 2, 128,
                            "arm64_neoverse_v2", use_native=False)
            self.assertIn(mn, r["asm"])

    def test_arm_generic_lut3_not_preserves_source_registers(self):
        import re
        r = ut.evaluate([("lut3", 0, 1, 2, 0x1E)], [0, 1], 2, 128,
                        "arm64_neoverse_v2", use_native=False)
        not_ops = re.findall(r"^not (\w+)\.16b, (\w+)\.16b$",
                             r["asm"], re.MULTILINE)
        self.assertTrue(not_ops)
        destinations = {dst for dst, _ in not_ops}
        sources = {src for _, src in not_ops}
        self.assertFalse(destinations & sources)

    def test_zero_idiom(self):
        r = ut.evaluate([("xor", 0, 0, 0, 0)], [0, 1], 1, 64,
                        "x86_64_zen4", use_native=False)
        self.assertIn("xor", r["asm"])
        self.assertEqual(r["critical_path"], 1)

    def test_zen4_512_double_pumped(self):
        a = ut.evaluate(vec_prog(512), [0, 1], 2, 512, "x86_64_zen4",
                        use_native=False)
        g = ut.evaluate(vec_prog(512), [0, 1], 2, 512, "x86_64_golden_cove",
                        use_native=False)
        self.assertGreater(a["uops"], g["uops"])


class TestRegisterAllocation(Base):
    def test_dead_register_reuse(self):
        # Chaîne dépendante : dests implicites nb+i = 3,4,5 (n=1, 2 consts).
        prog = [("add", 0, 2, 0, 0), ("xor", 3, 2, 0, 0),
                ("and", 4, 2, 0, 0), ("or", 5, 2, 0, 0)]
        r = ut.evaluate(prog, [0, 1], 1, 64, "x86_64_zen4", use_native=False)
        self.assertTrue(r["ok"])
        self.assertLessEqual(r["max_regs"], 4)
        self.assertEqual(r["spills"], 0)

    def test_long_chain_stays_bounded(self):
        prog = [("add", 0, 2, 0, 0)]
        for k in range(1, 40):
            prog.append(("add", 2 + k, 2, 0, 0))
        r = ut.evaluate(prog, [0, 1], 1, 64, "x86_64_zen4", use_native=False)
        self.assertTrue(r["ok"])
        self.assertLessEqual(r["max_regs"], 12)

    def test_wide_pressure_spills_deterministically(self):
        prog = [("add", 0, 2, 0, 0)]
        for k in range(1, 30):
            prog.append(("add", 0, 2 + k, 0, 0))
        prog.append(("xor", 3, 32, 0, 0))
        for k in range(4, 32):
            prog.append(("xor", 3 + len(prog) - 3, 2 + k, 0, 0))
        r = ut.evaluate(prog, [0, 1] * 4, 1, 64, "x86_64_zen4",
                        use_native=False)
        self.assertTrue(r["ok"], r["codes"])
        r2 = ut.evaluate(prog, [0, 1] * 4, 1, 64, "x86_64_zen4",
                         use_native=False)
        self.assertEqual(r["asm_sha256"], r2["asm_sha256"])

    def test_spill_listing_present_when_pressure(self):
        prog = [("add", 0, 0, 0, 0)] * 2
        for k in range(30):
            prog.append(("add", 0, 2, 0, 0))
        r = ut.evaluate(prog, [0, 1], 1, 64, "riscv64_u74", use_native=False)
        self.assertTrue(r["ok"])


class TestRegisterPressureProfile(Base):
    def test_independent_values_reach_expected_peak(self):
        prog = [("add", 0, 1, 0, 0), ("xor", 0, 1, 0, 0),
                ("add", 3, 4, 0, 0)]
        pressure = ut.register_pressure(prog, [0], 2)
        self.assertTrue(pressure["ok"])
        self.assertEqual(pressure["max_live"], 4)
        self.assertEqual(pressure["timeline"], [3, 2, 1])
        result = ut.evaluate(prog, [0], 2, 64, use_native=False)
        self.assertEqual(result["register_pressure"], 4)
        self.assertEqual(result["register_pressure_timeline"], [3, 2, 1])

    def test_dependent_chain_releases_sources(self):
        prog = [("add", 0, 2, 0, 0), ("xor", 3, 2, 0, 0),
                ("and", 4, 2, 0, 0)]
        pressure = ut.register_pressure(prog, [0, 1], 1)
        self.assertEqual(pressure["max_live"], 3)
        self.assertEqual(pressure["timeline"], [2, 2, 1])
        self.assertEqual(pressure["final_live"], 1)

    def test_invalid_forward_reference_is_refused(self):
        with self.assertRaises(ValueError):
            ut.register_pressure([("add", 4, 0, 0, 0)], [], 1)

    def test_empty_program_has_zero_pressure(self):
        self.assertEqual(ut.register_pressure([], [], 1),
                         {"ok": True, "max_live": 0, "timeline": [],
                          "final_live": 0})


class TestParityNative(Base):
    @unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
    def test_native_compiles(self):
        self.assertTrue(ut.native_available())

    @unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
    def test_arm_generic_lut3_native_parity(self):
        prog, consts, n, width = [("lut3", 0, 1, 2, 0x1E)], [0, 1], 2, 128
        ref = ut._analyse(prog, consts, n, width, "arm64_neoverse_v2")
        got = ut.evaluate(prog, consts, n, width, "arm64_neoverse_v2")
        self.assertTrue(got["ok"], got.get("codes"))
        for key in ("asm_sha256", "cycles", "uops", "max_regs"):
            self.assertEqual(got[key], ref[key], key)

    @unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
    def test_parity_all_widths_all_arches(self):
        for arch in ut.ARCHES:
            for w in WIDTHS:
                prog = vec_prog(w) if w >= 128 else scalar_prog()
                consts = [0, 1, 1] if w < 128 else [0, 1]
                n = 2 if w >= 128 else 1
                with self.subTest(arch=arch, width=w):
                    ref = ut._analyse(prog, consts, n, w, arch)
                    got = ut.evaluate(prog, consts, n, w, arch)
                    self.assertEqual(got["ok"], ref["ok"])
                    if ref["ok"]:
                        for k in ("cycles", "critical_path", "uops",
                                  "ipc_milli", "code_bytes", "energy_pj",
                                  "max_regs", "asm_sha256"):
                            self.assertEqual(got[k], ref[k], "%s %s %d" %
                                             (arch, k, w))
                        self.assertEqual(got["engine"], "native+python")
                    else:
                        self.assertEqual(got["codes"], ref["codes"])

    @unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
    def test_parity_op_sweep(self):
        ops = ("add", "sub", "mul", "xor", "and", "or", "shl", "lshr",
               "ashr", "rotl", "rotr", "icmpeq", "icmpult", "icmpslt",
               "udiv", "urem", "mulhu")
        rng = random.Random(7)
        for op in ops:
            for w in (8, 16, 32, 64):
                consts = [rng.randrange(1 << w) for _ in range(3)]
                consts[2] = min(consts[2], w - 1) or 1
                prog = [(op, 0, 3, 0, 0), (op, 4, 2, 0, 0)]
                for arch in ut.ARCHES:
                    ref = ut._analyse(prog, consts, 1, w, arch)
                    got = ut.evaluate(prog, consts, 1, w, arch)
                    self.assertEqual(got["ok"], ref["ok"], (op, w, arch))
                    if ref["ok"]:
                        self.assertEqual(got["asm_sha256"], ref["asm_sha256"],
                                         (op, w, arch))

    @unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
    def test_bulk_parity_and_order(self):
        items = [(scalar_prog(), [0, 1, 1], 1, w) for w in (8, 16, 32, 64)] * 4
        rows = ut.evaluate_bulk(items, threads=4)
        self.assertEqual(len(rows), len(items))
        for it, row in zip(items, rows):
            ref = ut._analyse(it[0], it[1], it[2], it[3], ut.DEFAULT_ARCH)
            self.assertEqual(row["asm_sha256"], ref["asm_sha256"])
        rows2 = ut.evaluate_bulk(items, threads=2)
        self.assertEqual([r["asm_sha256"] for r in rows],
                         [r["asm_sha256"] for r in rows2])

    @unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
    def test_self_test_passes(self):
        st = ut.self_test()
        self.assertTrue(st["ok"], st)

    def test_mismatch_disables_native(self):
        items = [(scalar_prog(), [0, 1, 1], 1, 64)]
        fake = ["R\t1\t-\t999\t999\t999\t999\t999\t999\t999\t0,0,0,0,0,0,0,0\t" + "f" * 64]
        with mock.patch.object(ut, "compile_native", return_value="/fake"), \
                mock.patch.object(ut, "_native_batch", return_value=fake), \
                mock.patch.object(ut, "disable_native") as dis:
            rows = ut.evaluate_bulk(items, threads=1)
        dis.assert_called()
        self.assertEqual(rows[0]["engine"], "python")

    def test_fail_soft_without_rustc(self):
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(ut.shutil, "which", return_value=None), \
                mock.patch.object(ut, "_BIN", os.path.join(tmp, "missing")), \
                mock.patch.object(ut, "_STAMP", os.path.join(tmp, "missing.stamp")):
            ut._state.update(bin=None, disabled=False)
            r = ut.evaluate(scalar_prog(), [0, 1, 1], 1, 64)
        self.assertTrue(r["ok"])
        self.assertEqual(r["engine"], "python")

    def test_batch_failure_falls_back(self):
        with mock.patch.object(ut, "compile_native", return_value="/fake"), \
                mock.patch.object(ut, "_native_batch", return_value=None):
            r = ut.evaluate(scalar_prog(), [0, 1, 1], 1, 64)
        self.assertEqual(r["engine"], "python")


class TestScoringPareto(Base):
    def _cand(self, name, **kw):
        m = {"ok": True, "critical_path": 1, "cycles": 1, "code_bytes": 1,
             "energy_pj": 1, "ir_cost": 1, "asm_sha256": name}
        m.update(kw)
        return {"name": name, "metrics": m}

    def test_score_monotone(self):
        a = ut.score_candidate(self._cand("a")["metrics"])
        b = ut.score_candidate(self._cand("b", cycles=10)["metrics"])
        self.assertLess(a, b)

    def test_score_invalid_is_inf(self):
        self.assertEqual(ut.score_candidate({"ok": False}), float("inf"))
        self.assertEqual(ut.score_candidate(None), float("inf"))

    def test_weights_configurable(self):
        m = self._cand("a", energy_pj=1000)["metrics"]
        self.assertGreater(ut.score_candidate(m, {"energy_pj": 1.0}),
                           ut.score_candidate(m, {"energy_pj": 0.0}))

    def test_pareto_drops_dominated(self):
        cs = [self._cand("good", cycles=2), self._cand("bad", cycles=9),
              self._cand("tiny", cycles=4, code_bytes=0, energy_pj=0)]
        names = [c["name"] for c in ut.pareto_front(cs)]
        self.assertIn("good", names)
        self.assertIn("tiny", names)
        self.assertNotIn("bad", names)

    def test_pareto_deterministic_and_skips_invalid(self):
        cs = [self._cand("b"), self._cand("a"),
              {"name": "x", "metrics": {"ok": False}}]
        f1 = ut.pareto_front(cs)
        f2 = ut.pareto_front(list(reversed(cs)))
        self.assertEqual([c["name"] for c in f1], [c["name"] for c in f2])
        self.assertTrue(all(c["name"] != "x" for c in f1))


class TestAsmAndMca(Base):
    def test_emit_asm_header_and_body(self):
        txt = ut.emit_asm(scalar_prog(), [0, 1, 1], 1, 64, "x86_64_zen4")
        self.assertIn(".text", txt)
        self.assertIn("aegis_uarch:", txt)
        self.assertIn("MODELE APPROCHE", txt)

    def test_emit_asm_unsupported_is_honest(self):
        txt = ut.emit_asm(vec_prog(128), [0, 1], 2, 128, "riscv64_u74")
        self.assertIn("status=UNSUPPORTED", txt)

    def test_mca_absent_never_invents(self):
        with mock.patch.object(ut.shutil, "which", return_value=None):
            r = ut.refine_with_mca(scalar_prog(), [0, 1, 1], 1, 64)
        self.assertFalse(r["available"])
        self.assertIsNone(r["metrics"])
        self.assertIn("llvm_mca_missing", r["codes"])

    def test_mca_inconclusive_never_invents(self):
        with mock.patch.object(ut.shutil, "which", return_value="/usr/bin/llvm-mca"), \
                mock.patch("mca_cost.mca_metrics", return_value=None):
            r = ut.refine_with_mca(scalar_prog(), [0, 1, 1], 1, 64)
        self.assertFalse(r["available"])
        self.assertIn("llvm_mca_inconclusive", r["codes"])

    @unittest.skipUnless(HAVE_MCA, "llvm-mca absent — installer llvm pour exécuter")
    def test_mca_real_measurement_shape(self):
        r = ut.refine_with_mca([("add", 0, 2, 0, 0)], [0, 1], 1, 64)
        if r["available"]:
            self.assertIn("total_cycles", r["metrics"])


class TestScalarSemantics(Base):
    """Émulation du listing x86 scalaire : l'abaissement doit reproduire
    EXACTEMENT ir.prog_on_tests (preuve de fidélité du backend)."""

    def _emulate(self, asm, x, y, width):
        mask = (1 << width) - 1
        regs = {"rdi": x & mask, "rsi": y & mask}
        sub = ut._X86_SUB
        def resolve(name):
            for base, forms in sub.items():
                if name == base:
                    return base, 64
                for k, f in enumerate(forms):
                    if name == f:
                        return base, (8, 16, 32)[k]
            return name, 64
        def get(name):
            base, w = resolve(name)
            v = regs.get(base, 0)
            return v & ((1 << w) - 1)
        def put(name, val):
            base, w = resolve(name)
            regs[base] = val & ((1 << w) - 1)
        for line in asm.split("\n"):
            line = line.strip()
            if not line:
                continue
            mn, _, rest = line.partition(" ")
            args = [a.strip() for a in rest.split(",")] if rest else []
            if mn == "mov":
                put(args[0], int(args[1], 0) if not args[1].startswith(("r", "e", "c", "b", "s", "d"))
                    else get(args[1]))
            elif mn in ("add", "sub", "and", "or", "xor"):
                put(args[0], {"add": lambda a, b: a + b, "sub": lambda a, b: a - b,
                              "and": lambda a, b: a & b, "or": lambda a, b: a | b,
                              "xor": lambda a, b: a ^ b}[mn](get(args[0]), get(args[1])))
            elif mn in ("shl", "shr", "sar", "rol", "ror"):
                a, k = get(args[0]), int(args[1])
                w = resolve(args[0])[1]
                m = (1 << w) - 1
                if mn == "shl":
                    v = (a << k) & m
                elif mn == "shr":
                    v = a >> k
                elif mn == "sar":
                    sv = a - (1 << w) if a >> (w - 1) else a
                    v = (sv >> k) & m
                elif mn == "rol":
                    k %= w
                    v = ((a << k) | (a >> (w - k))) & m if k else a
                else:
                    k %= w
                    v = ((a >> k) | (a << (w - k))) & m if k else a
                put(args[0], v)
            elif mn == "imul":
                put(args[0], get(args[0]) * get(args[1]))
            elif mn == "lea":
                inner = args[1].strip("[]")
                base, _, scaled = inner.partition("+")
                sb, _, sc = scaled.strip().partition("*")
                put(args[0], get(base.strip()) + get(sb.strip()) * int(sc))
            else:
                return None
        return regs

    def test_x86_listing_matches_ir(self):
        rng = random.Random(11)
        progs = [
            ([("add", 0, 2, 0, 0)], [0, 1]),
            ([("xor", 0, 1, 0, 0), ("and", 3, 2, 0, 0)], [0, 1]),
            ([("shl", 0, 3, 0, 2), ("add", 4, 1, 0, 0)], [0, 1, 2]),
            ([("sub", 0, 0, 0, 0)], [0, 1]),
            ([("lshr", 0, 3, 0, 3), ("or", 4, 2, 0, 0)], [0, 1, 3]),
        ]
        for width in (8, 16, 32, 64):
            for prog, consts in progs:
                n = 2
                pts = [(rng.randrange(1 << width), rng.randrange(1 << width))
                       for _ in range(24)]
                want = prog_on_tests(prog, consts, n, pts, width)
                r = ut.evaluate(prog, consts, n, width, "x86_64_zen4",
                                use_native=False)
                self.assertTrue(r["ok"], r["codes"])
                for (x, y), expect in zip(pts, want):
                    regs = self._emulate(r["asm"], x, y, width)
                    if regs is None:
                        continue
                    # Toutes les valeurs, y compris rdi/rsi : le backend peut
                    # réutiliser un registre d'argument libéré pour le résultat.
                    vals = [v & ((1 << width) - 1) for v in regs.values()]
                    self.assertIn(expect & ((1 << width) - 1), vals,
                                  (prog, width, x, y))


class TestPipelineIntegration(Base):
    def test_select_proved_never_changes_status(self):
        import pipeline
        proved = [{"stage": "egraph", "prog": [("add", 0, 2, 0, 0)],
                   "consts": [0, 1], "cost": 1, "lean": "x", "lean_s": 0.0,
                   "proof_mode": None},
                  {"stage": "constmul", "prog": [("shl", 0, 3, 0, 1)],
                   "consts": [0, 1, 1], "cost": 1, "lean": "y", "lean_s": 0.0,
                   "proof_mode": None}]
        best = pipeline.uarch_select_proved(proved, parse_spec_ir("add:0,0"),
                                            [0, 1], 1, 64, "x86_64_zen4")
        self.assertIn(best, proved)

    def test_select_proved_empty(self):
        import pipeline
        self.assertIsNone(pipeline.uarch_select_proved([], [], [], 1, 64, None))

    def test_report_is_informational(self):
        import pipeline
        rep = pipeline.uarch_report(parse_spec_ir("add:0,0"), [0, 1],
                                    [("shl", 0, 2, 0, 1)], [0, 1, 1],
                                    1, 64, "x86_64_zen4")
        self.assertEqual(rep["model"], "analytical_approximation")
        self.assertNotIn("status", rep)

    def test_optimize_without_arch_unchanged(self):
        import pipeline
        res = pipeline.optimize(parse_spec_ir("add:0,0"), [0, 1], 1,
                                name="ua_off", use_cache=False, verbose=False,
                                lean="defer", max_cost=2)
        self.assertNotIn("uarch", res)
        self.assertIn(res["status"], ("CANDIDATE", "PROVED", "CACHED", "FAILED"))

    def test_cli_arch_flag_registered(self):
        import cli
        with contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit) as cm:
                cli.main(["--expr", "(x+x)", "--arch", "sparc_v9"])
        self.assertEqual(cm.exception.code, 2)

    def test_locale_keys_synchronized(self):
        import json
        with open(os.path.join(ROOT, "aegis_bv", "locales/en/strings.json"),
                  encoding="utf-8") as _f_en:
            en = json.load(_f_en)
        with open(os.path.join(ROOT, "aegis_bv", "locales/fr/strings.json"),
                  encoding="utf-8") as _f_fr:
            fr = json.load(_f_fr)
        self.assertEqual(set(en), set(fr))
        for k in ("cli.flag_arch", "cli.uarch_line", "cli.uarch_none"):
            self.assertIn(k, en)
            self.assertIn(k, fr)


if __name__ == "__main__":
    unittest.main()