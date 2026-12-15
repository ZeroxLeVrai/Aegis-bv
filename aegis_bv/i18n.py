"""Aegis-bv — i18n : sélection de langue (EN/FR), locales et traduction.

Priorité de `select_language_interactive()` :
  1. `AEGIS_LANG` (en/fr)            → appliquée sans prompt.
  2. `~/.aegis_lang`                 → langue sauvegardée chargée sans prompt.
  3. terminal interactif (isatty)    → prompt bilingue AU TOUT DÉBUT :
         Select language / Choisissez votre langue :
           1) English (default)
           2) Français
         Choice [1/2]:
       le choix est sauvegardé dans `~/.aegis_lang` et SEUL le dossier
       `locales/<lang>/` est chargé.
  4. non interactif (CI/tests/pipe)  → `fr` par défaut (compatibilité
       historique avec la suite de tests existante, aucun prompt).

`ensure_locale(lang)` cherche `locales/<lang>/strings.json` dans le dépôt
local, puis le cache `~/.cache/aegis-bv/locales/<lang>/strings.json`, puis
télécharge UNIQUEMENT ce fichier (jamais l'autre langue) depuis
raw.githubusercontent.com. Hors-ligne : dictionnaire de secours minimal.

Règle stricte : les STATUTS MACHINE (`PROVED`, `CACHED`, `CANDIDATE`,
`FAILED`, `BUDGET_EXHAUSTED`, …), les clés JSON et le code Lean généré ne
sont JAMAIS traduits — `tr()` retourne la clé telle quelle si aucune entrée
n'existe, et aucun statut machine n'est présent dans les fichiers de locale.
"""

import json
import os
import sys

SUPPORTED_LANGS = ("en", "fr")
DEFAULT_LANG = "fr"
RAW_URL = ("https://raw.githubusercontent.com/ZeroxLeVrai/Aegis-bv/main/"
           "aegis_bv/locales/{lang}/strings.json")

# Points d'ancrage remplaçables par les tests (isolations tmp).
PKG_ROOT = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CACHE_DIR = os.path.join(os.path.expanduser("~"), ".cache", "aegis-bv", "locales")
LANG_FILE = os.path.join(os.path.expanduser("~"), ".aegis_lang")

_lang = None
_strings = {}
_strings_lang = None

# Dictionnaire de secours minimal (hors-ligne, locale indisponible).
_FALLBACK = {
    "en": {
        "boot.banner": " Aegis-bv — Lean 4-certified BitVec superoptimizer · Colab bootstrap",
        "boot.repo_ready": "  ✓ repository ready in {path} ({how})",
        "boot.repo_error": "  ✗ repository fetch: {etype} : {e}",
        "boot.interrupted": "\n⏹ interrupted — Optimized_*.lean deliverables remain valid.",
        "menu.goodbye": "\nBye — the Optimized_*.lean deliverables remain valid.",
        "menu.choice_prompt": "  Your choice: ",
        "cli.status_line": "\nstatus   : {status}",
    },
    "fr": {
        "boot.banner": " Aegis-bv — Superoptimiseur certifié Lean 4 · amorce Colab",
        "boot.repo_ready": "  ✓ dépôt prêt dans {path} ({how})",
        "boot.repo_error": "  ✗ récupération du dépôt : {etype} : {e}",
        "boot.interrupted": "\n⏹ interrompu — les livrables Optimized_*.lean restent valides.",
        "menu.goodbye": "\nÀ bientôt — les livrables Optimized_*.lean restent valides.",
        "menu.choice_prompt": "  Ton choix : ",
        "cli.status_line": "\nstatut   : {status}",
    },
}


def _check_lang(lang):
    lang = (lang or "").strip().lower()
    if lang not in SUPPORTED_LANGS:
        raise ValueError(f"langue non supportée : {lang!r} (choix : {', '.join(SUPPORTED_LANGS)})")
    return lang


def get_lang():
    """Langue active (défaut `fr` tant qu'aucune sélection n'a eu lieu)."""
    return _lang or DEFAULT_LANG


def _persist(lang):
    try:
        with open(LANG_FILE, "w", encoding="utf-8") as f:
            f.write(lang)
    except OSError:
        pass


def _load_strings(lang):
    path = ensure_locale(lang)
    if path is None:
        return {}
    try:
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            return {str(k): str(v) for k, v in data.items()}
    except (OSError, ValueError):
        pass
    return {}


def ensure_locale(lang):
    """Vérifie/télécharge `locales/<lang>/strings.json` (UN SEUL fichier).

    Ordre : package installé (aegis_bv/locales) → dépôt local → cache
    `~/.cache/aegis-bv/locales/<lang>/` → téléchargement
    raw.githubusercontent.com (uniquement la langue demandée).
    Retourne le chemin du fichier, ou None si indisponible (hors-ligne).
    """
    lang = _check_lang(lang)
    for base in (PKG_ROOT, REPO_ROOT):
        local = os.path.join(base, "locales", lang, "strings.json")
        if os.path.isfile(local):
            return local
    cached = os.path.join(CACHE_DIR, lang, "strings.json")
    if os.path.isfile(cached):
        return cached
    # Import paresseux : urllib.request (http.client + email) coûte ~26 ms
    # à l'import, pour un seul appel réseau optionnel — hors du chemin
    # nominal (locale déjà en dépôt ou en cache).
    import urllib.request
    try:
        with urllib.request.urlopen(RAW_URL.format(lang=lang), timeout=30) as resp:
            data = resp.read()
    except Exception:
        return None
    try:
        os.makedirs(os.path.dirname(cached), exist_ok=True)
        tmp = cached + ".part"
        with open(tmp, "wb") as f:
            f.write(data)
        os.replace(tmp, cached)
    except OSError:
        return None
    return cached


def set_lang(lang, persist=False):
    """Définit la langue active et charge SON dossier de locale uniquement.

    `persist=True` réécrit `~/.aegis_lang` (bascule à chaud du menu).
    """
    global _lang, _strings, _strings_lang
    lang = _check_lang(lang)
    _lang = lang
    _strings = _load_strings(lang)
    _strings_lang = lang
    if persist:
        _persist(lang)
    return lang


def select_language_interactive():
    """Sélection de langue au démarrage (voir la docstring du module).

    Encadré interactif : 62 caractères intérieurs, padding appliqué AVANT
    toute couleur ANSI (aucune couleur ici — le box reste aligné partout).
    """
    env = os.environ.get("AEGIS_LANG", "").strip().lower()
    if env in SUPPORTED_LANGS:
        return set_lang(env)
    if os.path.isfile(LANG_FILE):
        try:
            with open(LANG_FILE, encoding="utf-8") as f:
                saved = f.read().strip().lower()
        except OSError:
            saved = ""
        if saved in SUPPORTED_LANGS:
            return set_lang(saved)
    try:
        tty = bool(sys.stdin.isatty())
    except Exception:
        tty = False
    if tty:
        _W = 62

        def _row(s):
            return "║" + (" " + s).ljust(_W) + "║"

        print("╔" + "═" * _W + "╗")
        print(_row("Aegis-bv — Language Selection / Choix de la langue"))
        print("╠" + "═" * _W + "╣")
        print(_row("[1]  English  (default)"))
        print(_row("[2]  Français"))
        print("╚" + "═" * _W + "╝")
        try:
            choice = input("  Choice / Choix [1/2] : ").strip().lower()
        except (EOFError, OSError):
            choice = ""
        lang = "fr" if choice == "2" else "en"
        return set_lang(lang, persist=True)
    return set_lang(DEFAULT_LANG)


def toggle_language(persist=True):
    """Bascule EN↔FR (option `L` du menu) ; télécharge l'autre dossier."""
    return set_lang("fr" if get_lang() == "en" else "en", persist=persist)


def tr(key, **kwargs):
    """Traduit `key` dans la langue active ; ne traduit JAMAIS les statuts
    machine (aucune entrée n'existe pour eux → la clé est retournée telle
    quelle). Formatage `.format(**kwargs)` tolérant aux erreurs."""
    global _strings, _strings_lang
    lang = get_lang()
    if _strings_lang != lang:
        _strings = _load_strings(lang)
        _strings_lang = lang
    s = _strings.get(key)
    if s is None:
        s = _FALLBACK.get(lang, {}).get(key)
    if s is None:
        s = key
    if kwargs:
        try:
            s = s.format(**kwargs)
        except Exception:
            pass
    return s


# Alias de module : `from i18n import …` (cli.py / menu.py / boot.py via
# sys.path aegis_bv/) et `from aegis_bv.i18n import …` partagent le même
# état de langue (un seul dict chargé, une seule sélection).
for _alias in ("i18n", "aegis_bv.i18n"):
    sys.modules.setdefault(_alias, sys.modules[__name__])
