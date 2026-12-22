"""Tests 0.5.1 — inlining inter-procédural, SROA pile, boucles symboliques,
SLP nouvelle génération (<8 x i32> / <16 x i8>), réductions horizontales
(vhadd32/vhxor32) et masques vectoriels (vselect32).

1. Versions alignées 0.5.1 (paquet, pyproject, CHANGELOG, READMEs, template).
2. Inlining : fonction pure inlinée dans son appelant, récursion directe ET
   mutuelle rejetée (fail-closed), impureté (load/store/call) rejetée,
   optimisation du module fusionné via opt_aegis.optimize_module.
3. SROA : promotion alloca → SSA (candidates + rewrite + pass), refus des
   échappements (call, store du pointeur, ret, gep, hors bloc, largeur),
   memory_pass fail-closed sans Lean (texte INCHANGÉ).
4. Boucles symboliques : accumulation linéaire réduite en forme close O(1)
   (différentiel sur N aléatoires), Kernighan abaissé en SWAR (différentiel
   vs popcount de référence sur 500 points 64 bits) ; certify=True sans
   Lean → texte inchangé (fail-closed).
5. SLP : <8 x i32> (align 32) et <16 x i8> (align 16) détectés et émis,
   alignement insuffisant refusé, noyaux Lean dédiés sans sorry ;
   certify=True sans Lean → inchangé.
6. vhadd32/vhxor32/vselect32 : différentiel vs référence par voie sur
   128/256/512, rejet width 64, parse_spec_ir, émission Lean extractLsb'
   sans sorry, émission C/Rust (intrinsics blendv/AVX-512/NEON) sur statut
   PROVED factice, SimdEmitRefused si non PROVED.

Fail-closed partout : sans Lean, les chemins de preuve sont SKIPPÉS ou
honorés comme échecs honnêtes — jamais un faux OK.
"""

import os
import random
import re
import shutil
import sys
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import aegis_bv  # noqa: E402
import emit_simd  # noqa: E402
import ir as ir_mod  # noqa: E402
import ll_ast  # noqa: E402
import mem_sym  # noqa: E402
import mem_vec  # noqa: E402
import opt_aegis  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None
M64 = (1 << 64) - 1
M32 = (1 << 32) - 1

_BIN_EVAL = {
    "add": lambda a, b, w: (a + b) & ((1 << w) - 1),
    "sub": lambda a, b, w: (a - b) & ((1 << w) - 1),
    "mul": lambda a, b, w: (a * b) & ((1 << w) - 1),
    "and": lambda a, b, w: a & b,
    "or": lambda a, b, w: a | b,
    "xor": lambda a, b, w: a ^ b,
    "lshr": lambda a, b, w: a >> b,
    "shl": lambda a, b, w: (a << b) & ((1 << w) - 1),
}


def eval_ll_module(text, env):
    """Mini-évaluateur IR texte (bloc droit, binaires entiers + ret) —
    suffit aux sorties des passes inlining / SROA / boucles (sans phi).
    N'évalue que la DERNIÈRE fonction du module (les helpers inlinés
    restent définis mais ne sont pas exécutés)."""
    last = text.rfind("define ")
    if last < 0:
        return None
    text = text[last:]
    regs = dict(env)
    ret = None
    for ln in text.splitlines():
        ls = ln.strip()
        if ls.startswith("define ") or ls == "}" or not ls:
            continue
        if ls.startswith("br") or ls.startswith("store"):
            continue
        if ls.startswith("ret"):
            tok = ls.split()[-1]
            ret = regs[tok[1:]] if tok.startswith("%") else int(tok, 0)
            continue
        m = re.match(r"%([\w.$]+) = (\w+) i(\d+) "
                     r"([%\w.$-]+)\s*,\s*([%\w.$-]+)$", ls)
        if not m:
            continue
        dst, op, w, a, b = m.groups()
        w = int(w)
        va = regs[a[1:]] if a.startswith("%") else int(a, 0)
        vb = regs[b[1:]] if b.startswith("%") else int(b, 0)
        regs[dst] = _BIN_EVAL[op](va, vb, w)
    return ret


class TestVersion051(unittest.TestCase):
    def test_version_aligned(self):
        self.assertEqual(aegis_bv.__version__, "0.6.6")
        with open(os.path.join(ROOT, "pyproject.toml")) as f:
            self.assertIn('version = "0.6.6"', f.read())
        with open(os.path.join(ROOT, "CHANGELOG.md")) as f:
            self.assertIn("## 0.5.1", f.read())
        # La doc doit référencer la version COURANTE (lue dynamiquement,
        # pas en dur) — alignement automatique des versions (0.6.1).
        for md in ("README.md", "README.fr.md", "CONTRIBUTING.md",
                   "ARCHITECTURE.md"):
            with open(os.path.join(ROOT, md)) as f:
                self.assertIn(aegis_bv.__version__, f.read())
        tpl = os.path.join(ROOT, ".github", "ISSUE_TEMPLATE",
                           "bug_report.md")
        with open(tpl) as f:
            self.assertIn(aegis_bv.__version__, f.read())


_INLINE_PUR = '''define i64 @helper(i64 %x) {
entry:
  %r = add i64 %x, 5
  ret i64 %r
}

define i64 @caller(i64 %a) {
entry:
  %v = call i64 @helper(i64 %a)
  %w = mul i64 %v, 3
  ret i64 %w
}
'''

_INLINE_RECUR = '''define i64 @rec(i64 %x) {
entry:
  %c = icmp eq i64 %x, 0
  %r = add i64 %x, 1
  ret i64 %r
}

define i64 @main(i64 %a) {
entry:
  %v = call i64 @rec(i64 %a)
  ret i64 %v
}
'''

_INLINE_MUTUAL = '''define i64 @fa(i64 %x) {
entry:
  %v = call i64 @fb(i64 %x)
  %r = add i64 %v, 1
  ret i64 %r
}

define i64 @fb(i64 %x) {
entry:
  %v = call i64 @fa(i64 %x)
  %w = add i64 %v, 1
  ret i64 %w
}

define i64 @main(i64 %a) {
entry:
  %v = call i64 @fa(i64 %a)
  ret i64 %v
}
'''

_INLINE_IMPURE = '''define i64 @impure(ptr %p) {
entry:
  %v = load i64, ptr %p
  %r = add i64 %v, 1
  ret i64 %r
}

define i64 @main(ptr %p) {
entry:
  %v = call i64 @impure(ptr %p)
  ret i64 %v
}
'''


class TestInlining051(unittest.TestCase):
    def test_pure_helper_inlined(self):
        new, n = ll_ast.inline_pure_callees(_INLINE_PUR)
        self.assertEqual(n, 1)
        self.assertNotIn("call i64 @helper", new)
        # le corps de l'appelant contient désormais l'addition du helper
        self.assertIn("add i64 %a", new)
        # équation différentielle : caller(x) = (x + 5) * 3
        rng = random.Random(42)
        for _ in range(64):
            x = rng.getrandbits(64)
            self.assertEqual(eval_ll_module(new, {"a": x}),
                             ((x + 5) * 3) & M64)

    def test_direct_recursion_rejected(self):
        new, n = ll_ast.inline_pure_callees(_INLINE_RECUR)
        self.assertEqual(n, 0)
        self.assertIn("call i64 @rec", new)

    def test_mutual_recursion_rejected(self):
        new, n = ll_ast.inline_pure_callees(_INLINE_MUTUAL)
        self.assertEqual(n, 0)
        self.assertIn("call i64 @fb", new)
        self.assertIn("call i64 @fa", new)

    def test_impure_rejected(self):
        new, n = ll_ast.inline_pure_callees(_INLINE_IMPURE)
        self.assertEqual(n, 0)
        self.assertIn("call i64 @impure", new)

    def test_optimize_module_reports_inline(self):
        def noop(prog, consts, n_inputs, **kw):
            return {"status": "SKIPPED"}
        new, rep = opt_aegis.optimize_module(_INLINE_PUR,
                                             optimize_fn=noop,
                                             verbose=False)
        self.assertEqual(rep.get("inlined"), 1)
        self.assertNotIn("call i64 @helper", new)
        self.assertIn("loops", rep)


_SROA_OK = '''define i64 @f(i64 %a, i64 %b) {
entry:
  %p = alloca i64, align 8
  store i64 %a, ptr %p, align 8
  %x = load i64, ptr %p, align 8
  %y = add i64 %x, %b
  store i64 %y, ptr %p, align 8
  %z = load i64, ptr %p, align 8
  %r = mul i64 %z, 3
  ret i64 %r
}
'''


class TestSroa051(unittest.TestCase):
    def test_candidates_and_rewrite(self):
        import ll_ast as _ll
        mod = _ll.parse_module(_SROA_OK)
        cands = mem_sym.sroa_candidates(mod.functions[0])
        self.assertEqual(len(cands), 1)
        new, n = mem_sym.sroa_rewrite(_SROA_OK,
                                      {"f": (1, 99, cands)})
        self.assertEqual(n, 1)
        self.assertNotIn("alloca", new)
        self.assertNotIn("store ", new)
        self.assertNotIn("load ", new)
        rng = random.Random(7)
        for _ in range(64):
            a, b = rng.getrandbits(64), rng.getrandbits(64)
            self.assertEqual(eval_ll_module(new, {"a": a, "b": b}),
                             ((a + b) * 3) & M64)

    def test_escape_call_rejected(self):
        import ll_ast as _ll
        esc = _SROA_OK.replace("ret i64 %r",
                               "%q = call ptr @g(ptr %p)\n  ret i64 %r")
        mod = _ll.parse_module(esc)
        self.assertEqual(mem_sym.sroa_candidates(mod.functions[0]), [])

    def test_escape_store_ptr_rejected(self):
        import ll_ast as _ll
        esc = _SROA_OK.replace("ret i64 %r",
                               "store ptr %p, ptr %p2\n  ret i64 %r")
        mod = _ll.parse_module(esc)
        self.assertEqual(mem_sym.sroa_candidates(mod.functions[0]), [])

    def test_escape_ret_and_gep_rejected(self):
        import ll_ast as _ll
        for repl in ("ret ptr %p",
                     "%q = getelementptr i64, ptr %p, i64 1\n  ret i64 0"):
            esc = _SROA_OK.replace("ret i64 %r", repl)
            mod = _ll.parse_module(esc)
            self.assertEqual(mem_sym.sroa_candidates(mod.functions[0]), [],
                             repl)

    def test_load_before_store_rejected(self):
        import ll_ast as _ll
        esc = _SROA_OK.replace("store i64 %a, ptr %p, align 8\n  ",
                               "%t = load i64, ptr %p, align 8\n  ")
        mod = _ll.parse_module(esc)
        self.assertEqual(mem_sym.sroa_candidates(mod.functions[0]), [])

    def test_width_mismatch_rejected(self):
        import ll_ast as _ll
        esc = _SROA_OK.replace("store i64 %a, ptr %p, align 8",
                               "store i32 %a, ptr %p, align 4")
        mod = _ll.parse_module(esc)
        self.assertEqual(mem_sym.sroa_candidates(mod.functions[0]), [])

    def test_cross_block_rejected(self):
        import ll_ast as _ll
        esc = _SROA_OK.replace("\n  %z = load i64, ptr %p, align 8",
                               "\nother:\n  %z = load i64, ptr %p, align 8")
        mod = _ll.parse_module(esc)
        self.assertEqual(mem_sym.sroa_candidates(mod.functions[0]), [])

    def test_sroa_pass_certified_ok(self):
        new, rep = mem_sym.sroa_pass(_SROA_OK, certify=True)
        self.assertEqual(rep["sroa"], 1)
        self.assertNotIn("alloca", new)

    def test_memory_pass_fail_closed_without_lean(self):
        env = dict(os.environ)
        env["AEGIS_MEM"] = "0"
        with mock.patch.dict(os.environ, env, clear=True):
            new, rep = mem_sym.memory_pass(_SROA_OK)
        self.assertEqual(rep.get("cert"), "SKIPPED")
        self.assertEqual(new, _SROA_OK)
        self.assertIn("sroa", rep)


_LINEAR_ACC = '''define i64 @acc(i64 %acc0, i64 %N) {
entry:
  br label %head
head:
  %i = phi i64 [ 0, %entry ], [ %iv, %head ]
  %acc = phi i64 [ %acc0, %entry ], [ %accv, %head ]
  %accv = add i64 %acc, 5
  %iv = add i64 %i, 1
  %c = icmp ult i64 %i, %N
  br i1 %c, label %head, label %exit
exit:
  %r = add i64 %acc, 0
  ret i64 %r
}
'''

_KERNIGHAN = '''define i64 @pc(i64 %x0) {
entry:
  br label %head
head:
  %x = phi i64 [ %x0, %entry ], [ %xv, %head ]
  %count = phi i64 [ 0, %entry ], [ %cntv, %head ]
  %t = add i64 %x, -1
  %xv = and i64 %x, %t
  %cntv = add i64 %count, 1
  %c = icmp ne i64 %x, 0
  br i1 %c, label %head, label %exit
exit:
  %r = add i64 %count, %x
  ret i64 %r
}
'''


class TestLoopIdioms051(unittest.TestCase):
    def test_linear_acc_closed_form(self):
        new, rep = ll_ast.loop_idiom_pass(_LINEAR_ACC, certify=False)
        self.assertEqual(rep["linear_acc"], 1)
        self.assertNotIn("phi ", new)
        rng = random.Random(11)
        for _ in range(200):
            acc0 = rng.getrandbits(64)
            n = rng.randrange(0, 4096)
            self.assertEqual(eval_ll_module(new, {"acc0": acc0, "N": n}),
                             (acc0 + 5 * n) & M64, (acc0, n))

    def test_kernighan_swar_differential(self):
        new, rep = ll_ast.loop_idiom_pass(_KERNIGHAN, certify=False)
        self.assertEqual(rep["kernighan"], 1)
        self.assertNotIn("phi ", new)
        self.assertNotIn("call ", new)
        rng = random.Random(13)
        for _ in range(500):
            x = rng.getrandbits(64)
            self.assertEqual(eval_ll_module(new, {"x0": x}),
                             bin(x).count("1"), hex(x))

    def test_certify_true_without_lean_is_noop(self):
        # Absence de Lean FORCÉE (pas déduite du snapshot module-level
        # HAVE_LEAN) : cli.py injecte ~/.elan/bin dans os.environ["PATH"]
        # à l'import — un HAVE_LEAN calculé avant peut être faux pendant
        # que run_lean trouve un lean réel plus tard dans la suite
        # (bug constaté Colab : linear_acc == 1 avec HAVE_LEAN False).
        from lean_server import ServerUnavailable
        with mock.patch("shutil.which", return_value=None), \
                mock.patch("lean_server.run_via_server",
                           side_effect=ServerUnavailable("sans lean")), \
                mock.patch("lean_judge._run_lean_process",
                           side_effect=FileNotFoundError(2, "lean")):
            new, rep = ll_ast.loop_idiom_pass(_LINEAR_ACC, certify=True)
        self.assertEqual(rep["linear_acc"], 0)
        self.assertEqual(new, _LINEAR_ACC)

    @unittest.skipUnless(HAVE_LEAN, "Lean 4 absent — preuve en CI")
    def test_linear_acc_lean_certificate(self):
        code = ll_ast.loop_idiom_lean("linear_acc", 64)
        self.assertNotIn("sorry", code)
        from lean_judge import run_lean
        st, info, _dt = run_lean(code, "aegis_t051_lin.lean", 0,
                                 keep=True, timeout=300)
        self.assertEqual(st, "OK", info)

    @unittest.skipUnless(HAVE_LEAN, "Lean 4 absent — preuve en CI")
    def test_kernighan_swar64_lean_certificate(self):
        code = ll_ast.loop_idiom_lean("kernighan", 64)
        self.assertNotIn("sorry", code)
        self.assertTrue(ll_ast.certify_loop_idiom("kernighan", 64))


def _slp_sample(ty, lanes, align="16", op="add"):
    geps = "\n".join(f"  %p{k} = getelementptr inbounds {ty}, ptr %p, "
                     f"i64 {k}" for k in range(lanes))
    loads = "\n".join(f"  %a{k} = load {ty}, ptr %p{k}"
                      for k in range(lanes))
    ops = "\n".join(f"  %r{k} = {op} {ty} %a{k}, %k"
                    for k in range(lanes))
    stores = "\n".join(f"  store {ty} %r{k}, ptr %p{k}"
                       for k in range(lanes))
    return (f"define i32 @f(ptr align {align} %p, i32 %k) {{\nentry:\n"
            f"{geps}\n{loads}\n{ops}\n{stores}\n  ret i32 0\n}}\n")


class TestSlpWide051(unittest.TestCase):
    def test_v8i32_detected_and_emitted(self):
        sample = _slp_sample("i32", 8, align="32")
        groups = mem_vec.find_fusable_groups(sample)
        self.assertEqual(len(groups), 1)
        g = groups[0]
        self.assertEqual((g["elem_bits"], g["lanes"]), (32, 8))
        new, fused = mem_vec.vectorize_mem(sample, certify=False)
        self.assertEqual(fused, [("add", "%p")])
        self.assertIn("load <8 x i32>, ptr %p, align 32", new)
        self.assertIn("store <8 x i32> %mv1vr, ptr %p, align 32", new)

    def test_v16i8_detected_and_emitted(self):
        sample = _slp_sample("i8", 16, align="16")
        groups = mem_vec.find_fusable_groups(sample)
        self.assertEqual([(g["elem_bits"], g["lanes"]) for g in groups],
                         [(8, 16)])
        new, fused = mem_vec.vectorize_mem(sample, certify=False)
        self.assertEqual(fused, [("add", "%p")])
        self.assertIn("load <16 x i8>, ptr %p, align 16", new)

    def test_v8i32_insufficient_align_rejected(self):
        sample = _slp_sample("i32", 8, align="16")
        self.assertEqual(mem_vec.find_fusable_groups(sample), [])

    def test_v4_regression(self):
        sample = _slp_sample("i32", 4, align="16")
        new, fused = mem_vec.vectorize_mem(sample, certify=False)
        self.assertEqual(fused, [("add", "%p")])
        self.assertIn("load <4 x i32>, ptr %p, align 16", new)

    def test_certify_true_without_lean_is_noop(self):
        # Absence de Lean FORCÉE (voir TestLoopIdioms051 : le snapshot
        # HAVE_LEAN peut diverger du PATH runtime après l'auto-injection
        # de cli.py).
        from lean_server import ServerUnavailable
        sample = _slp_sample("i32", 8, align="32")
        with mock.patch("shutil.which", return_value=None), \
                mock.patch("lean_server.run_via_server",
                           side_effect=ServerUnavailable("sans lean")), \
                mock.patch("lean_judge._run_lean_process",
                           side_effect=FileNotFoundError(2, "lean")):
            new, fused = mem_vec.vectorize_mem(sample, certify=True)
        self.assertEqual(fused, [])
        self.assertEqual(new, sample)

    def test_lean_kernels_well_formed(self):
        for (eb, ln) in ((32, 4), (32, 8), (8, 16)):
            for op in ("add", "sub", "xor"):
                code = mem_vec._kernel_lean_code(op, eb, ln)
                self.assertNotIn("sorry", code)
                name = mem_vec._shape_kernel_name(op, eb, ln)
                self.assertIn(f"theorem {name} ", code)
                self.assertIn(f"#print axioms {name}", code)
                if op != "xor":
                    half = eb // 4
                    lane_l = "0x" + ("7" + "F" * (half - 1)) * ln
                    self.assertIn(lane_l, code)

    @unittest.skipUnless(HAVE_LEAN, "Lean 4 absent — preuve en CI")
    def test_lean_kernels_proved(self):
        from lean_judge import run_lean
        for (eb, ln) in ((32, 8), (8, 16)):
            for op in ("add", "sub", "xor"):
                code = (mem_vec._kernel_lean_code(op, eb, ln))
                from lean_judge import LEAN_HEADER
                st, _info, _dt = run_lean(
                    LEAN_HEADER + "\n" + code,
                    f"aegis_t051_kernel_{op}_{eb}x{ln}.lean", 8,
                    keep=True, timeout=300)
                self.assertEqual(st, "OK", (op, eb, ln))


class TestHorizontalSimd051(unittest.TestCase):
    def _ref(self, op, a, b, c, w):
        lanes = w // 32
        lane = lambda v, k: (v >> (32 * k)) & 0xFFFFFFFF
        if op == "vhadd32":
            return sum(lane(a, k) for k in range(lanes)) & 0xFFFFFFFF
        if op == "vhxor32":
            r = 0
            for k in range(lanes):
                r ^= lane(a, k)
            return r
        out = 0
        for k in range(lanes):
            ak = lane(a, k)
            out |= (lane(c, k) if ak & 0x80000000
                    else lane(b, k)) << (32 * k)
        return out

    def test_differential_all_widths(self):
        rng = random.Random(19)
        for w in (128, 256, 512):
            for _ in range(200):
                a, b, c = (rng.getrandbits(w), rng.getrandbits(w),
                           rng.getrandbits(w))
                for op in ("vhadd32", "vhxor32"):
                    self.assertEqual(ir_mod.ir_eval(op, a, b, 0, w),
                                     self._ref(op, a, b, 0, w), (op, w))
                self.assertEqual(ir_mod.ir_eval("vselect32", a, b, c, w),
                                 self._ref("vselect32", a, b, c, w), w)
            # cas limites
            self.assertEqual(ir_mod.ir_eval("vhadd32", 0, 0, 0, w), 0)
            self.assertEqual(ir_mod.ir_eval("vhxor32", 0, 0, 0, w), 0)

    def test_width_64_rejected(self):
        for op in ("vhadd32", "vhxor32", "vselect32"):
            with self.assertRaises(ValueError):
                ir_mod.ir_eval(op, 1, 1, 1, 64)
            self.assertFalse(ir_mod.simd_width_ok(op, 64))
            self.assertTrue(all(ir_mod.simd_width_ok(op, w)
                                for w in (128, 256, 512)))

    def test_tables_and_arity(self):
        for op in ("vhadd32", "vhxor32", "vselect32"):
            self.assertIn(op, ir_mod.OPS)
            self.assertIn(op, ir_mod.SIMD_OPS)
        self.assertEqual(ir_mod.OP_ARITY["vhadd32"], 1)
        self.assertEqual(ir_mod.OP_ARITY["vhxor32"], 1)
        self.assertEqual(ir_mod.OP_ARITY["vselect32"], 3)
        self.assertIn("vselect32", ir_mod.ARITY3_OPS)
        self.assertNotIn("vselect32", ir_mod.SYNTH_OPS)

    def test_spec_ir_and_prog_on_tests(self):
        for w in (128, 256, 512):
            prog = ir_mod.parse_spec_ir(
                "vhadd32:0,0;vhxor32:1,0;vselect32:3,4,3")
            tests = [(0xFFFFFFFFFFFFFFFF, 0x0F0F0F0F, 0x5A5A5A5A),
                     (0, 1, 2),
                     (0x80000000800000008000000080000000, 7, 9)]
            out = ir_mod.prog_on_tests(prog, [], 3, tests, width=w)
            ref = []
            for t in tests:
                h = ir_mod.ir_eval("vhadd32", t[0], 0, 0, w)
                x = ir_mod.ir_eval("vhxor32", t[1], 0, 0, w)
                ref.append(ir_mod.ir_eval("vselect32", h, x, h, w))
            self.assertEqual(out, ref, w)

    def test_prog_to_lean_extractlsb_no_sorry(self):
        for w in (128, 256, 512):
            prog = ir_mod.parse_spec_ir(
                "vhadd32:0,0;vhxor32:1,0;vselect32:0,1,2")
            lean = ir_mod.prog_to_lean(prog, [], 3, width=w)
            self.assertIn("extractLsb'", lean)
            self.assertNotIn("sorry", lean)

    def _fake_res(self, width, spec):
        return {"status": "PROVED", "hypotheses": [], "width": width,
                "prog": ir_mod.parse_spec_ir(spec), "consts": [],
                "lean": "fake-certificate"}

    def test_emit_c_and_rust_intrinsics(self):
        spec = "vhadd32:0,0;vhxor32:1,0;vselect32:3,4,3"
        for w in (128, 256, 512):
            res = self._fake_res(w, spec)
            c = emit_simd.emit_simd_c(res, 3)
            rust = emit_simd.emit_simd_rust(res, 3)
            if w == 512:
                self.assertIn("_mm512_mask_blend_epi32", c)
                self.assertIn("_mm512_cmplt_epi32_mask", c)
                self.assertIn("_mm512_extracti32x4_epi32", c)
            else:
                self.assertIn("blendv", c)
                self.assertIn("shuffle_epi32", c)
                self.assertIn("0xB1", c)
                self.assertIn("0x4E", c)
            self.assertIn("blendv" if w != 512 else "mask_blend", rust)
            self.assertNotIn("sorry", c)

    def test_emit_neon_vselect_only(self):
        res = self._fake_res(128, "vselect32:0,1,2")
        rust = emit_simd.emit_simd_rust(res, 3)
        self.assertIn("vbslq_s32", rust)
        self.assertIn("aarch64", rust)
        res = self._fake_res(128, "vhadd32:0,0")
        rust = emit_simd.emit_simd_rust(res, 3)
        self.assertNotIn("aarch64", rust)

    def test_emit_refused_without_proved(self):
        res = self._fake_res(128, "vhadd32:0,0")
        res["status"] = "UNKNOWN"
        with self.assertRaises(emit_simd.SimdEmitRefused):
            emit_simd.emit_simd_c(res, 3)
        with self.assertRaises(emit_simd.SimdEmitRefused):
            emit_simd.emit_simd_rust(res, 3)

    def test_emit_refused_with_hypotheses(self):
        res = self._fake_res(128, "vhadd32:0,0")
        res["hypotheses"] = ["nsw"]
        with self.assertRaises(emit_simd.SimdEmitRefused):
            emit_simd.emit_simd_c(res, 3)


if __name__ == "__main__":
    unittest.main()
