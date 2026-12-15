"""Tests i18n : sélection EN/FR, persistance ~/.aegis_lang, téléchargement
sélectif d'un SEUL fichier locales/<lang>/strings.json, bascule à chaud,
flag --lang, invariance des statuts machine."""

import io
import json
import os
import shutil
import sys
import tempfile
import unittest
import urllib.request
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from aegis_bv import i18n  # noqa: E402


class FakeTty(io.StringIO):
    """stdin interactif (isatty() → True) avec entrée scriptée."""

    def isatty(self):
        return True


class FakePipe(io.StringIO):
    """stdin non interactif (CI/tests)."""

    def isatty(self):
        return False


class I18nCase(unittest.TestCase):
    """Isolation : aucun accès au vrai ~/.aegis_lang ni au réseau."""

    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="aegis_i18n_")
        self.lang_file = os.path.join(self.tmp, ".aegis_lang")
        self.cache = os.path.join(self.tmp, "cache", "aegis-bv", "locales")
        self._old = (i18n.LANG_FILE, i18n.CACHE_DIR, i18n.PKG_ROOT,
                     i18n.REPO_ROOT, i18n._lang, i18n._strings,
                     i18n._strings_lang)
        i18n.LANG_FILE = self.lang_file
        i18n.CACHE_DIR = self.cache
        i18n.PKG_ROOT = os.path.join(ROOT, "aegis_bv")
        i18n.REPO_ROOT = ROOT  # locales réelles → aucun téléchargement
        i18n._lang = None
        i18n._strings = {}
        i18n._strings_lang = None
        self._env = os.environ.pop("AEGIS_LANG", None)

    def tearDown(self):
        (i18n.LANG_FILE, i18n.CACHE_DIR, i18n.PKG_ROOT, i18n.REPO_ROOT,
         i18n._lang, i18n._strings, i18n._strings_lang) = self._old
        if self._env is not None:
            os.environ["AEGIS_LANG"] = self._env
        else:
            os.environ.pop("AEGIS_LANG", None)
        shutil.rmtree(self.tmp, ignore_errors=True)

    def no_prompt(self):
        """input() ne doit JAMAIS être appelé hors prompt interactif."""
        return mock.patch("builtins.input",
                          side_effect=AssertionError("prompt inattendu"))


class TestSelection(I18nCase):
    def test_choice_1_is_english(self):
        with mock.patch.object(sys, "stdin", FakeTty("1\n")):
            lang = i18n.select_language_interactive()
        self.assertEqual(lang, "en")
        self.assertEqual(i18n.get_lang(), "en")
        with open(self.lang_file, encoding="utf-8") as f:
            self.assertEqual(f.read().strip(), "en")
        # les textes suivent la langue choisie
        self.assertIn("remain valid", i18n.tr("menu.goodbye"))

    def test_choice_2_is_french(self):
        with mock.patch.object(sys, "stdin", FakeTty("2\n")):
            lang = i18n.select_language_interactive()
        self.assertEqual(lang, "fr")
        with open(self.lang_file, encoding="utf-8") as f:
            self.assertEqual(f.read().strip(), "fr")
        self.assertIn("À bientôt", i18n.tr("menu.goodbye"))

    def test_persisted_file_loaded_without_prompt(self):
        with open(self.lang_file, "w", encoding="utf-8") as f:
            f.write("fr")
        with mock.patch.object(sys, "stdin", FakeTty("1\n")), self.no_prompt():
            lang = i18n.select_language_interactive()
        self.assertEqual(lang, "fr")  # le fichier gagne sur le prompt

    def test_env_var_used_without_prompt(self):
        os.environ["AEGIS_LANG"] = "en"
        with mock.patch.object(sys, "stdin", FakeTty("2\n")), self.no_prompt():
            self.assertEqual(i18n.select_language_interactive(), "en")

    def test_non_interactive_defaults_to_french(self):
        with mock.patch.object(sys, "stdin", FakePipe("")), self.no_prompt():
            self.assertEqual(i18n.select_language_interactive(), "fr")
        self.assertFalse(os.path.exists(self.lang_file))  # défaut non persisté

    def test_invalid_saved_file_ignored(self):
        with open(self.lang_file, "w", encoding="utf-8") as f:
            f.write("de")
        with mock.patch.object(sys, "stdin", FakePipe("")), self.no_prompt():
            self.assertEqual(i18n.select_language_interactive(), "fr")


class TestDownload(I18nCase):
    """Téléchargement sélectif : UN SEUL fichier, jamais l'autre langue."""

    def setUp(self):
        super().setUp()
        i18n.PKG_ROOT = os.path.join(self.tmp, "no-locales")
        i18n.REPO_ROOT = os.path.join(self.tmp, "no-locales")  # pas de local
        self.urls = []

        class FakeResp:
            def __init__(self, data):
                self._data = data

            def read(self):
                return self._data

            def __enter__(self):
                return self

            def __exit__(self, *a):
                return False

        real_locale = {}
        for lang in ("en", "fr"):
            with open(os.path.join(ROOT, "aegis_bv", "locales", lang,
                                   "strings.json"), encoding="utf-8") as f:
                real_locale[lang] = f.read().encode("utf-8")

        def fake_urlopen(url, timeout=None):
            self.urls.append(url)
            lang = "en" if "/locales/en/" in url else (
                "fr" if "/locales/fr/" in url else "?")
            return FakeResp(real_locale[lang])

        self._p = mock.patch.object(urllib.request, "urlopen",
                                    side_effect=fake_urlopen)
        self._p.start()

    def tearDown(self):
        self._p.stop()
        super().tearDown()

    def test_ensure_locale_downloads_only_requested_language(self):
        p = i18n.ensure_locale("en")
        self.assertIsNotNone(p)
        self.assertTrue(os.path.isfile(p))
        self.assertEqual(len(self.urls), 1)
        self.assertIn("/locales/en/strings.json", self.urls[0])
        self.assertFalse(any("/locales/fr/" in u for u in self.urls))

    def test_selection_downloads_one_file_then_toggle_downloads_the_other(self):
        with mock.patch.object(sys, "stdin", FakeTty("1\n")):
            i18n.select_language_interactive()  # en
        fr_urls = [u for u in self.urls if "/locales/fr/" in u]
        self.assertEqual(fr_urls, [])  # fr jamais téléchargé avant le choix
        i18n.set_lang("fr", persist=True)  # bascule → second dossier
        self.assertEqual(sum("/locales/fr/" in u for u in self.urls), 1)
        self.assertEqual(sum("/locales/en/" in u for u in self.urls), 1)

    def test_offline_falls_back_without_crash(self):
        self._p.stop()
        with mock.patch.object(urllib.request, "urlopen",
                               side_effect=OSError("offline")):
            self.assertIsNone(i18n.ensure_locale("en"))
        # tr() retombe sur le dictionnaire de secours en mémoire
        self.assertEqual(i18n.get_lang(), "fr")
        self.assertIn("Aegis-bv", i18n.tr("boot.banner"))


class TestLanguageBoxFormat(I18nCase):
    """V22.2 : encadré de sélection exactement aligné — 62 caractères
    intérieurs (64 avec les bordures), padding AVANT toute couleur ANSI."""

    def test_box_exact_alignment(self):
        buf = io.StringIO()
        with mock.patch.object(sys, "stdout", buf), \
                mock.patch.object(sys, "stdin", FakeTty("1\n")):
            i18n.select_language_interactive()
        lines = buf.getvalue().splitlines()
        self.assertEqual(len(lines), 7)  # 6 lignes d'encadré + prompt
        box = lines[:6]
        self.assertEqual(box[0][0], "╔")
        self.assertEqual(box[0][-1], "╗")
        self.assertEqual(box[2][0], "╠")
        self.assertEqual(box[2][-1], "╣")
        self.assertEqual(box[5][0], "╚")
        self.assertEqual(box[5][-1], "╝")
        # 62 caractères intérieurs sur les séparateurs, 64 sur le total
        for row in (box[0], box[2], box[5]):
            self.assertEqual(len(row), 64)
            self.assertEqual(set(row[1:-1]), {"═"})
        for row in (box[1], box[3], box[4]):
            self.assertEqual(len(row), 64)
            self.assertTrue(row.startswith("║ "))
            self.assertTrue(row.endswith(" ║"))
        self.assertIn("Aegis-bv — Language Selection / Choix de la langue",
                      box[1])
        self.assertIn("[1]  English  (default)", box[3])
        self.assertIn("[2]  Français", box[4])
        self.assertEqual(lines[6], "  Choice / Choix [1/2] : ")

    def test_boot_box_identical(self):
        """Le mini-i18n de boot.py embarque le MÊME encadré (62 intérieur)."""
        import boot
        buf = io.StringIO()
        with mock.patch.object(sys, "stdout", buf), \
                mock.patch.object(sys, "stdin", FakeTty("1\n")), \
                mock.patch.dict(os.environ, {"AEGIS_LANG": ""}), \
                mock.patch.object(os.path, "expanduser",
                                  return_value=os.path.join(self.tmp, "home")):
            lang = boot._mini_select()
        self.assertEqual(lang, "en")
        lines = buf.getvalue().splitlines()
        self.assertEqual(len(lines), 7)  # 6 lignes d'encadré + prompt
        for row in lines[:6]:
            self.assertEqual(len(row), 64)
        self.assertEqual(lines[6], "  Choice / Choix [1/2] : ")
        self.assertIn("Language Selection / Choix de la langue", lines[1])
        self.assertIn("[1]  English  (default)", lines[3])
        self.assertIn("[2]  Français", lines[4])


class TestHotToggle(I18nCase):
    def test_toggle_switches_texts_and_persists(self):
        i18n.set_lang("en")
        self.assertIn("remain valid", i18n.tr("menu.goodbye"))
        i18n.toggle_language()  # → fr, persist
        self.assertEqual(i18n.get_lang(), "fr")
        self.assertIn("À bientôt", i18n.tr("menu.goodbye"))
        with open(self.lang_file, encoding="utf-8") as f:
            self.assertEqual(f.read().strip(), "fr")
        i18n.toggle_language(persist=False)
        self.assertEqual(i18n.get_lang(), "en")

    def test_set_lang_rejects_unknown(self):
        with self.assertRaises(ValueError):
            i18n.set_lang("de")


class TestCliFlag(I18nCase):
    def test_flag_lang_en_sets_language(self):
        import cli
        with mock.patch.object(cli, "optimize"), redirect_stderr():
            code = cli.main(["--lang", "en", "--free-consts", "9"])
        self.assertEqual(code, 2)  # validation --free-consts refuse
        self.assertEqual(i18n.get_lang(), "en")

    def test_flag_lang_rejected_value(self):
        import cli
        with redirect_stderr():
            with self.assertRaises(SystemExit):
                cli.main(["--lang", "de"])


def redirect_stderr():
    from contextlib import redirect_stderr as _rs
    return _rs(io.StringIO())


class TestMachineStatusInvariance(I18nCase):
    STATUSES = ["PROVED", "CACHED", "CANDIDATE", "FAILED", "BUDGET_EXHAUSTED",
                "TIMEOUT", "EXHAUSTED_NO_CANDIDATE", "EQUIVALENT_PROVED",
                "CANDIDATE_REJECTED", "NOT_FOUND_WITHIN_BUDGET", "ZERO",
                "IDENTITY", "ERROR", "OK", "FAIL", "NO_ARTIFACT", "PARTIAL",
                "COST_MISMATCH", "EMIT_REFUSED", "SIMD_REFUSED",
                "PROVED_OPTIMAL_IN_SPACE", "OPTIMALITY_UNKNOWN"]

    def test_statuses_never_translated(self):
        for lang in ("en", "fr"):
            i18n.set_lang(lang)
            for st in self.STATUSES:
                self.assertEqual(i18n.tr(st), st,
                                 f"statut machine traduit en {lang}: {st}")

    def test_locales_contain_no_machine_status_key(self):
        for lang in ("en", "fr"):
            with open(os.path.join(ROOT, "aegis_bv", "locales", lang,
                                   "strings.json"), encoding="utf-8") as f:
                data = json.load(f)
            for st in self.STATUSES:
                self.assertNotIn(st, data)
                self.assertNotIn(st.lower().replace("_", "."), data)

    def test_same_keysets_en_fr(self):
        with open(os.path.join(ROOT, "aegis_bv", "locales", "en", "strings.json"),
                  encoding="utf-8") as f:
            en = json.load(f)
        with open(os.path.join(ROOT, "aegis_bv", "locales", "fr", "strings.json"),
                  encoding="utf-8") as f:
            fr = json.load(f)
        self.assertEqual(set(en), set(fr))


if __name__ == "__main__":
    unittest.main()
