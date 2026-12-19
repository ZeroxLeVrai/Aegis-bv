"""Tests 0.6.0 — kernel lexer Rust (ll_lexer.rs) vs référence Python.

Le kernel n'est PAS dans le TCB (un lexer ne décide jamais d'un statut) ;
ces tests verrouillent son contrat : équivalence exacte avec _tokenize_py
(y compris les quirks : `0x10` → num+id, hex atteignable seulement via
`+0x…`, cmt_block qui avale `!…`), refus propre des entrées non gérées
(→ fallback Python, qui lève l'erreur canonique), canary, opt-in
`AEGIS_RUST_LEX=1`. Sans rustc, tout est skip (comme les oracles Lean).
"""

import os
import unittest

import aegis_bv.ll_ast as ll_ast

BIG_UNIT = ("define i64 @f(i64 %a, i64 %b) {\n"
            "entry:\n  %s = add i64 %a, %b\n  %m = mul i64 %s, 73\n"
            "  ; commentaire\n  %c = icmp sgt i64 %m, 0\n"
            "  br i1 %c, label %t, label %e\n"
            "t:\n  ret i64 %m\n"
            "e:\n  ret i64 0\n}\n")

CASES = [
    "0x10", "-0x10", "+0x10", "0x3FF0000000000000", "1.5e+10", "1e", "1E5",
    "%a = fadd i64 %b, -1", 'c"str"', 'c"unterminated', "!meta !0 !x",
    "!{ i32 1 }", '"multi\nline"', '"esc\\"ape"', '"unterminated',
    "<< >> < > =", "; c\n%b", "attr #0", "%-.$x", "@g.h", "%é", "?", "-",
    "%x = add i64 %a, -6148914691236517206", "a.b_c", "%$", "#",
    "%v = getelementptr inbounds i8, ptr %p, i64 4",
    "%v = call i64 @g(ptr noundef %p) #0",
    "<4 x i32> <i32 1, i32 -2, i32 3, i32 4>",
]


def _kernel_ok():
    return ll_ast._compile_lexer() is not None


class TestLexerRustEquivalence(unittest.TestCase):
    """Équivalence kernel Rust / référence Python (quirks inclus)."""

    def setUp(self):
        if not _kernel_ok():
            self.skipTest("rustc absent — kernel lexer indisponible")

    def test_equivalence_battery(self):
        for t in CASES:
            with self.subTest(src=t):
                try:
                    ref = ll_ast._tokenize_py(t)
                    ref_err = None
                except ValueError as e:
                    ref, ref_err = None, str(e)
                got = ll_ast._tokenize_rust(t)
                if ref_err is not None:
                    self.assertIsNone(
                        got,
                        f"entrée invalide {t!r} : le kernel doit refuser "
                        "(fallback Python, erreur canonique)")
                elif got is None:
                    pass  # refus fail-soft (ex. non-ASCII) → fallback Python
                else:
                    self.assertEqual(got, ref)

    def test_equivalence_big_fixture(self):
        src = BIG_UNIT * 500
        self.assertEqual(ll_ast._tokenize_rust(src), ll_ast._tokenize_py(src))

    def test_canary_is_equivalent(self):
        self.assertEqual(ll_ast._tokenize_rust(ll_ast._LEXER_CANARY),
                         ll_ast._tokenize_py(ll_ast._LEXER_CANARY))

    def test_canary_covers_tricky_branches(self):
        toks = ll_ast._tokenize_py(ll_ast._LEXER_CANARY)
        kinds = {k for k, _, _ in toks}
        for k in ("cstr", "local", "global", "num", "hex", "id", "punct",
                  "attr"):
            self.assertIn(k, kinds)


class TestLexerFailSoft(unittest.TestCase):
    """Fail-soft : sans kernel ou sur échec, _tokenize_py reste la référence
    et les erreurs sont identiques."""

    def test_opt_in_flag_gates_kernel(self):
        self.assertFalse(ll_ast._LEXER_OPT_IN)
        src = BIG_UNIT * 500
        self.assertEqual(ll_ast.tokenize(src), ll_ast._tokenize_py(src))

    def test_kernel_error_falls_back_to_canonical_error(self):
        if not _kernel_ok():
            self.skipTest("rustc absent — kernel lexer indisponible")
        old = ll_ast._LEXER_OPT_IN
        ll_ast._LEXER_OPT_IN = True
        try:
            with self.assertRaises(ValueError) as ctx:
                ll_ast.tokenize(BIG_UNIT * 500 + "\n  %x = oops ? bad\n")
            self.assertIn("caractère LLVM inattendu '?'", str(ctx.exception))
        finally:
            ll_ast._LEXER_OPT_IN = old

    def test_kernel_never_touches_small_inputs(self):
        if not _kernel_ok():
            self.skipTest("rustc absent — kernel lexer indisponible")
        old = ll_ast._LEXER_OPT_IN
        ll_ast._LEXER_OPT_IN = True
        try:
            small = "%a = add i64 %b, 1"
            self.assertEqual(ll_ast.tokenize(small),
                             ll_ast._tokenize_py(small))
        finally:
            ll_ast._LEXER_OPT_IN = old


if __name__ == "__main__":
    unittest.main()
