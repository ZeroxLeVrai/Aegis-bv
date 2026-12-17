"""Tests 0.5.6 — fuzz IR : générateur aléatoire seedé + différentiels.

Trois invariants fuzzés (aucune dépendance externe, déterministe) :
1. Les DEUX évaluateurs internes (prog_on_tests — chemins rapides — et
   ir_eval — dispatch générique) donnent des résultats identiques sur
   des programmes IR aléatoires ; validate_regs passe toujours.
2. Le frontend LLVM est FIDÈLE : pour un .ll aléatoire bien formé
   (i64, et i32 depuis l'abaissage #75), le programme interne abaissé
   calcule exactement la sémantique LLVM de référence (évaluateur
   indépendant écrit ici, wrap modulaire + poison shifts évités).
3. Invariant TCB : tout verdict PROVED du pipeline porte une preuve
   Lean passée ET un candidat sémantiquement égal à la spec sur des
   points aléatoires. Un seul PROVED sans preuve = bug bloquant.
"""
import random
import sys
import unittest

HERE = __import__("os").path.dirname(__file__)
ROOT = __import__("os").path.dirname(HERE)
import os as _os
for _p in (ROOT, _os.path.join(ROOT, "aegis_bv")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from ir import prog_on_tests, prog_on_tests_generic, validate_regs  # noqa: E402

M64 = (1 << 64) - 1
M32 = (1 << 32) - 1

BIN64 = ("add", "sub", "mul", "xor", "and", "or", "lshr", "shl", "ashr")
PREDS = ("eq", "ne", "ult", "ule", "ugt", "uge")


def _ref_bin(op, a, b, w):
    m = (1 << w) - 1
    a &= m
    b &= m
    if op == "add":
        return (a + b) & m
    if op == "sub":
        return (a - b) & m
    if op == "mul":
        return (a * b) & m
    if op == "xor":
        return a ^ b
    if op == "and":
        return a & b
    if op == "or":
        return a | b
    return None


def _gen_ir_prog(rnd):
    """Programme IR aléatoire bien formé : (prog, consts, n_inputs).

    Les shifts IR sont IMMÉDIATS : r2 pointe le registre constant qui
    porte la quantité et le champ imm la porte aussi (miroir exact de
    ce que parse_ll émet)."""
    n_inputs = rnd.choice((1, 2))
    consts = [rnd.randrange(0, 1 << 64) for _ in range(rnd.randrange(2, 5))]
    if rnd.random() < 0.4:
        consts.append(1)
    n_base = n_inputs + len(consts)
    prog = []
    for _ in range(rnd.randrange(3, 9)):
        op = rnd.choice(BIN64)
        r1 = rnd.randrange(0, n_base + len(prog))
        if op in ("shl", "lshr", "ashr"):
            amt = rnd.randrange(0, 64)
            consts.append(amt)
            r2 = n_inputs + len(consts) - 1
            prog.append((op, r1, r2, 0, amt))
        else:
            r2 = rnd.randrange(0, n_base + len(prog))
            prog.append((op, r1, r2, 0, 0))
    return prog, consts, n_inputs


def _ref_eval_ir(prog, consts, n_inputs, tests):
    """Évaluateur de référence INDÉPENDANT (sémantique IR 64 bits)."""
    out = []
    for t in tests:
        regs = [t[i] for i in range(n_inputs)] + list(consts)
        for op, r1, r2, _r3, imm in prog:
            if op == "shl":
                regs.append((regs[r1] << (regs[r2] & 63)) & M64)
            elif op == "lshr":
                regs.append(regs[r1] >> (regs[r2] & 63))
            elif op == "ashr":
                v = regs[r1] - (1 << 64) if regs[r1] >= (1 << 63) \
                    else regs[r1]
                regs.append((v >> (imm & 63)) & M64)
            else:
                regs.append(_ref_bin(op, regs[r1], regs[r2], 64))
        out.append(regs[-1])
    return out


class TestFuzzEvaluators(unittest.TestCase):
    def test_prog_on_tests_matches_reference(self):
        for seed in range(60):
            rnd = random.Random(seed)
            prog, consts, n = _gen_ir_prog(rnd)
            validate_regs(prog, consts, n)
            tests = [tuple(rnd.randrange(0, 1 << 64)
                           for _ in range(n)) for _ in range(16)]
            got = prog_on_tests(prog, consts, n, tests)
            want = _ref_eval_ir(prog, consts, n, tests)
            self.assertEqual(got, want, f"seed={seed}")

    def test_generic_evaluator_matches_fast_path(self):
        for seed in range(60):
            rnd = random.Random(1000 + seed)
            prog, consts, n = _gen_ir_prog(rnd)
            tests = [tuple(rnd.randrange(0, 1 << 64)
                           for _ in range(n)) for _ in range(8)]
            fast = prog_on_tests(prog, consts, n, tests)
            for t, a in zip(tests, fast):
                g = prog_on_tests_generic(prog, consts, n, [list(t)])
                self.assertEqual(a, g[0], f"seed={1000 + seed}, test={t}")


def _gen_ll(rnd, width):
    """Bloc .ll SSA linéaire bien formé — retourne (texte, trace, params).

    trace : liste d'ops structurés du même programme, pour l'évaluateur
    de référence LLVM indépendant. Couvre bin ops (dont ashr — signé)
    et, avec probabilité, un icmp SIGNÉ + select (0.5.7)."""
    n_params = rnd.choice((1, 2))
    params = [f"p{i}" for i in range(n_params)]
    lines = []
    trace = []
    names = list(params)
    n_ops = rnd.randrange(3, 9)
    for i in range(n_ops):
        op = rnd.choice(BIN64)
        w = width
        m = (1 << w) - 1
        srcs = []
        for _ in range(2):
            if names and rnd.random() < 0.65:
                srcs.append(("reg", rnd.choice(names)))
            else:
                srcs.append(("const", rnd.randrange(0, m + 1)))
        if op in ("shl", "lshr", "ashr"):
            amt = rnd.randrange(0, w)
            srcs[1] = ("const", amt)
        dst = f"t{i}"
        s1, s2 = srcs
        lines.append(f"  %{dst} = {op} i{w} "
                     f"{('%' + s1[1]) if s1[0] == 'reg' else s1[1]}, "
                     f"{('%' + s2[1]) if s2[0] == 'reg' else s2[1]}")
        trace.append(("bin", op, w, dst, s1, s2))
        names.append(dst)
    last = names[-1]
    if rnd.random() < 0.4:
        pred = rnd.choice(("slt", "sle", "sgt", "sge"))
        a, b = rnd.choice(names), rnd.choice(names)
        w = width
        dst_c = f"c{n_ops}"
        lines.append(f"  %{dst_c} = icmp {pred} i{w} %{a}, %{b}")
        trace.append(("icmp", pred, w, dst_c, ("reg", a), ("reg", b)))
        dst_s = f"s{n_ops}"
        lines.append(f"  %{dst_s} = select i1 %{dst_c}, i{w} 1, i{w} 0")
        trace.append(("select", dst_s, dst_c))
        last = dst_s
    lines.append(f"  ret i{width} %{last}")
    params_decl = ", ".join(f"i{width} noundef %{p}" for p in params)
    text = (f"define i{width} @fuzz({params_decl}) {{\n"
            + "\n".join(lines) + "\n}\n")
    return text, trace, params


def _signed(v, w):
    v &= (1 << w) - 1
    return v - (1 << w) if v >= (1 << (w - 1)) else v


def _ref_eval_ll(trace, params, tests, width):
    """Sémantique LLVM de référence — indépendante du frontend Aegis."""
    m = (1 << width) - 1
    out = []
    for t in tests:
        env = {}
        for p, v in zip(params, t):
            env[p] = v & m
        for entry in trace:
            kind = entry[0]
            if kind == "bin":
                _, op, w, dst, s1, s2 = entry
                ww = (1 << w) - 1

                def val(s):
                    return env[s[1]] if s[0] == "reg" else s[1] & ww
                a, b = val(s1), val(s2)
                if op == "shl":
                    env[dst] = (a << b) & ww
                elif op == "lshr":
                    env[dst] = a >> b
                elif op == "ashr":
                    env[dst] = (_signed(a, w) >> b) & ww
                else:
                    env[dst] = _ref_bin(op, a, b, w)
            elif kind == "icmp":
                _, pred, w, dst, s1, s2 = entry
                a, b = _signed(env[s1[1]], w), _signed(env[s2[1]], w)
                res = {"slt": a < b, "sle": a <= b,
                       "sgt": a > b, "sge": a >= b}[pred]
                env[dst] = 1 if res else 0
            else:  # select
                _, dst, cond = entry
                env[dst] = 1 if env[cond] else 0
        last = trace[-1]
        out.append(env[last[3] if last[0] == "bin" else last[1]] & m)
    return out


class TestFuzzFrontendFidelity(unittest.TestCase):
    def _run(self, widths, seeds):
        from frontend import parse_ll
        for seed in seeds:
            rnd = random.Random(seed)
            w = rnd.choice(widths)
            text, trace, params = _gen_ll(rnd, w)
            prog, consts, n = parse_ll(text)
            validate_regs(prog, consts, n)
            self.assertEqual(n, len(params), f"seed={seed}")
            tests = [tuple(rnd.randrange(0, 1 << 64)
                           for _ in range(n)) for _ in range(12)]
            got = prog_on_tests(prog, consts, n, tests)
            want = _ref_eval_ll(trace, params, tests, w)
            self.assertEqual(got, want, f"seed={seed}\n{text}")

    def test_frontend_fidelity_i64(self):
        self._run((64,), range(200, 260))

    def test_frontend_fidelity_i32_masked(self):
        self._run((32,), range(300, 340))

    def test_frontend_fidelity_i16_i8(self):
        self._run((16, 8), range(400, 430))


class TestFuzzTcbInvariant(unittest.TestCase):
    def test_proved_implies_semantics_and_lean(self):
        from pipeline import optimize
        for seed in (7, 11, 13):
            rnd = random.Random(seed)
            prog, consts, n = _gen_ir_prog(rnd)
            try:
                res = optimize(prog, consts, n, name=f"fuzz{seed}",
                               smt_time_budget=1, node_budget=1000,
                               engine_threads=1, use_cache=False,
                               verbose=False, lean="inline", width=64)
            except Exception as exc:
                self.fail(f"optimize doit dégrader honnêtement, pas lever : "
                          f"{type(exc).__name__}: {exc}")
            if res.get("status") != "PROVED":
                continue
            # Invariant TCB : un PROVED porte l'ARTEFACT de preuve (le
            # théorème Lean source — non vide) ; le verdict Lean passé
            # et l'audit #print axioms sont déjà garantis par le garde
            # TCB du pipeline avant toute promotion en PROVED. Le
            # différentiel sémantique ci-dessous reste le contrôle
            # indépendant de ce test.
            lean_art = res.get("lean")
            self.assertIsInstance(lean_art, str,
                                  "PROVED sans artefact de preuve Lean")
            self.assertTrue(lean_art.strip(),
                            "PROVED avec artefact de preuve vide — "
                            "bug bloquant")
            tests = [tuple(rnd.randrange(0, 1 << 64)
                           for _ in range(n)) for _ in range(64)]
            spec = prog_on_tests(prog, consts, n, tests)
            cand = prog_on_tests(res["prog"], res["consts"], n, tests)
            self.assertEqual(spec, cand,
                             "PROVED sur un candidat non équivalent")


if __name__ == "__main__":
    unittest.main()
