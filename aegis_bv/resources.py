"""Aegis-bv V24.1 « Solid Gold Edition » — Gestionnaire de profils de puissance.

Détection matérielle SANS dépendance externe : `os.cpu_count()` pour les
cœurs, `/proc/meminfo` (MemAvailable/MemTotal) puis repli `os.sysconf` pour
la RAM. Aucun paquet tiers, aucune sous-commande shell.

`resolve_resource_plan(profile, max_ram_mb, threads, node_budget, smt_budget)`
retourne un plan déterministe :

  eco      : threads = min(2, cpus), RAM ≤ min(256, 25 % dispo),
             node_budget = 10 M, smt_budget = 15 s ;
  balanced : threads = cpus, RAM ≤ min(512, 35 % dispo),
             node_budget = 60 M, smt_budget = 15 s (0.4.9 : les blocages
             de 5 min observés sur bench_hash_4..7 n'ont jamais produit
             de candidat — 15 s suffit ; extreme garde 1200 s) ;
  max      : threads = cpus, RAM ≤ min(4096, 60 % dispo),
             node_budget = 500 M, smt_budget = 600 s ;
  extreme  : threads = cpus, RAM ≤ min(16384, 75 % dispo),
             node_budget = 2 G, smt_budget = 1200 s, et active
             AEGIS_KB=1, AEGIS_ENGINE_MULTIWIDTH=1, AEGIS_SIMD_SYNTH=1.

Custom (--max-ram-mb) : surcharge ram_cap_mb = max(32, MB) et recalcule
node_budget proportionnellement au quota RAM du profil (borné 10 M … 2 G).

`seen_bits` est dérivé du quota RAM : bits tels que la table de dédup
(8 octets/slot) tienne dans 75 % du quota — borné [10, 30], aligné sur
SEEN_BITS_MAX du moteur Rust (V24.1 : 30).

Le plan ne change JAMAIS la force des oracles : il ne borne que la RECHERCHE
(threads, budgets) — tout statut OK reste une preuve Bitwuzla + Lean intégrale.
"""

import os

PROFILES = ("eco", "balanced", "max", "extreme")
DEFAULT_PROFILE = "balanced"

_PROFILE_BASE = {
    # 0.6.1 — engine_timeout ajouté : garde dure de la recherche Rust.
    # 600 s par défaut était le pire cas CI (rust=TIMEOUT à 616 s) ;
    # les profils bornent maintenant ce timeout de façon proportionnée.
    "eco": {"ram_frac": 0.25, "ram_cap": 256, "node_budget": 10_000_000,
            "smt_budget": 15, "threads_cap": 2, "engine_timeout": 30},
    "balanced": {"ram_frac": 0.35, "ram_cap": 512, "node_budget": 60_000_000,
                 "smt_budget": 15, "threads_cap": None,
                 "engine_timeout": 60},
    "max": {"ram_frac": 0.60, "ram_cap": 4096, "node_budget": 500_000_000,
            "smt_budget": 600, "threads_cap": None, "engine_timeout": 300},
    "extreme": {"ram_frac": 0.75, "ram_cap": 16384, "node_budget": 2_000_000_000,
                "smt_budget": 1200, "threads_cap": None,
                "engine_timeout": 1200},
}

_SEEN_BITS_MIN = 10
_SEEN_BITS_MAX = 30


def detect_hardware():
    """(cpus, avail_mb, total_mb) — sans dépendance externe, fail-soft."""
    cpus = os.cpu_count() or 1
    avail_mb = total_mb = None
    try:
        with open("/proc/meminfo", "r", encoding="utf-8") as f:
            info = {}
            for line in f:
                if ":" in line:
                    k, _, v = line.partition(":")
                    info[k.strip()] = int(v.strip().split()[0])  # kB
        if "MemAvailable" in info:
            avail_mb = info["MemAvailable"] // 1024
        if "MemTotal" in info:
            total_mb = info["MemTotal"] // 1024
    except (OSError, ValueError, IndexError):
        pass
    if total_mb is None and os.name == "nt":
        try:
            import ctypes

            class _MEMORYSTATUSEX(ctypes.Structure):
                _fields_ = [
                    ("dwLength", ctypes.c_ulong),
                    ("dwMemoryLoad", ctypes.c_ulong),
                    ("ullTotalPhys", ctypes.c_ulonglong),
                    ("ullAvailPhys", ctypes.c_ulonglong),
                    ("ullTotalPageFile", ctypes.c_ulonglong),
                    ("ullAvailPageFile", ctypes.c_ulonglong),
                    ("ullTotalVirtual", ctypes.c_ulonglong),
                    ("ullAvailVirtual", ctypes.c_ulonglong),
                    ("ullAvailExtendedVirtual", ctypes.c_ulonglong),
                ]

            stat = _MEMORYSTATUSEX()
            stat.dwLength = ctypes.sizeof(_MEMORYSTATUSEX)
            if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(stat)):
                total_mb = stat.ullTotalPhys // (1024 * 1024)
                avail_mb = stat.ullAvailPhys // (1024 * 1024)
        except (OSError, AttributeError):
            pass
    if total_mb is None:
        try:
            page = os.sysconf("SC_PAGE_SIZE")
            pages = os.sysconf("SC_PHYS_PAGES")
            total_mb = (page * pages) // (1024 * 1024)
        except (ValueError, OSError, AttributeError):
            total_mb = None
    if avail_mb is None:
        avail_mb = total_mb
    return cpus, avail_mb, total_mb


def seen_bits_for_ram(ram_cap_mb):
    """Bits de table de dédup tenant dans 75 % du quota (8 octets/slot)."""
    slots = (max(32, int(ram_cap_mb)) * 1024 * 1024 * 0.75) // 8
    return max(_SEEN_BITS_MIN,
               min(_SEEN_BITS_MAX, int(slots).bit_length() - 1))


def resolve_resource_plan(profile=DEFAULT_PROFILE, max_ram_mb=None, threads=None,
                          node_budget=None, smt_budget=None):
    """Plan de ressources déterministe — jamais d'effet sur les oracles.

    Les paramètres explicites (threads/node_budget/smt_budget/max_ram_mb)
    surchargent le profil. Retourne un dict :
      {profile, cpus, avail_mb, total_mb, threads, ram_cap_mb, node_budget,
       smt_budget, seen_bits, env}
    `env` : variables d'environnement à activer (extreme : AEGIS_KB,
    AEGIS_ENGINE_MULTIWIDTH, AEGIS_SIMD_SYNTH).
    smt_budget identique (15 s) pour eco et balanced : DÉLIBÉRÉ (0.4.9) —
    les blocages de 5 min sur bench_hash_4..7 n'ont jamais produit de
    candidat ; 15 s suffit et eco→balanced ne promet PAS de résoudre
    smt_incomplete (seuls node_budget et la RAM augmentent).
    """
    if profile not in PROFILES:
        raise ValueError(f"profil inconnu : {profile!r} (attendu {PROFILES})")
    cpus, avail_mb, total_mb = detect_hardware()
    base = _PROFILE_BASE[profile]
    ram_frac = base["ram_frac"]
    node_budget_base = base["node_budget"]
    custom_ram = max_ram_mb is not None

    if custom_ram:
        ram_cap_mb = max(32, int(max_ram_mb))
    elif avail_mb is not None:
        ram_cap_mb = int(min(base["ram_cap"], avail_mb * ram_frac))
    else:
        ram_cap_mb = base["ram_cap"]
    ram_cap_mb = max(32, int(ram_cap_mb))

    if threads is not None:
        n_threads = max(1, int(threads))
    elif base["threads_cap"] is not None:
        n_threads = min(base["threads_cap"], cpus)
    else:
        n_threads = cpus

    if node_budget is not None:
        nb = max(1, int(node_budget))
    elif custom_ram:
        # Recalcul proportionnel au quota RAM du profil, borné 10 M … 2 G.
        denom = max(1, int(min(base["ram_cap"],
                               (avail_mb or base["ram_cap"]) * ram_frac)))
        frac = ram_cap_mb / denom
        nb = int(min(2_000_000_000, max(10_000_000,
                                        node_budget_base * frac)))
    else:
        nb = node_budget_base

    sb = smt_budget if smt_budget is not None else base["smt_budget"]
    et = base.get("engine_timeout", 600)

    env = {}
    if profile == "extreme":
        env = {"AEGIS_KB": "1", "AEGIS_ENGINE_MULTIWIDTH": "1",
               "AEGIS_SIMD_SYNTH": "1"}

    return {"profile": profile, "cpus": cpus, "avail_mb": avail_mb,
            "total_mb": total_mb, "threads": n_threads,
            "ram_cap_mb": ram_cap_mb, "node_budget": nb, "smt_budget": sb,
            "engine_timeout": et,
            "seen_bits": seen_bits_for_ram(ram_cap_mb), "env": env}


def apply_resource_plan(plan):
    """Active les variables d'environnement du plan (opt-in par profil).

    Ne touche QU'AUX accélérateurs de recherche (jamais aux oracles) ;
    retourne le plan inchangé pour chaînage."""
    for k, v in (plan.get("env") or {}).items():
        os.environ[k] = v
    return plan


def telemetry(plan):
    """(threads, ram_cap_mb, node_budget, smt_budget, seen_bits) — ligne
    de télémétrie matérielle affichée avant chaque optimisation."""
    return (plan["threads"], plan["ram_cap_mb"], plan["node_budget"],
            plan["smt_budget"], plan["seen_bits"])
