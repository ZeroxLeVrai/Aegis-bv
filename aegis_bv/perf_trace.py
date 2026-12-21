"""Aegis-bv — Attribution de temps par étage (observation pure).

`AEGIS_PERF_TRACE=1` active le cumul par span. Sans la variable, `span`
emet juste un yield : aucun compteur, aucune horloge, aucun verrou sur
le chemin de production — surcoût nul.

Ce module ne décide RIEN : il ne lit ni ne modifie un statut, à l'image
de `diagnose.py`. Il sert uniquement à appliquer la règle du dépôt
« identique ±5 % → retirer », accélérateur par accélérateur.

Artefact : `aegis_perf/1` (JSON-sérialisable via `snapshot()`).
"""

import os
import threading
import time
from contextlib import contextmanager

__all__ = ["enabled", "span", "note", "reset", "snapshot", "total", "SCHEMA"]

SCHEMA = "aegis_perf/1"

_LOCK = threading.Lock()
_TIMES = {}
_COUNTS = {}
_NOTES = {}


def enabled():
    return os.environ.get("AEGIS_PERF_TRACE") == "1"


@contextmanager
def span(label):
    """Chronomètre un bloc. Ne masque jamais une exception du bloc."""
    if not enabled():
        yield
        return
    t0 = time.perf_counter()
    try:
        yield
    finally:
        dt = time.perf_counter() - t0
        with _LOCK:
            _TIMES[label] = _TIMES.get(label, 0.0) + dt
            _COUNTS[label] = _COUNTS.get(label, 0) + 1


def note(key, value=1):
    """Compteur non temporel (hits de mémo, rejets, abandons…)."""
    if not enabled():
        return
    try:
        inc = int(value)
    except (TypeError, ValueError):
        return
    with _LOCK:
        _NOTES[key] = _NOTES.get(key, 0) + inc


def total(label):
    """Secondes cumulées pour un label (0.0 si absent)."""
    with _LOCK:
        return _TIMES.get(label, 0.0)


def reset():
    with _LOCK:
        _TIMES.clear()
        _COUNTS.clear()
        _NOTES.clear()


def snapshot():
    """Instantané JSON-sérialisable, trié pour un diff déterministe."""
    with _LOCK:
        spans = {}
        for label in sorted(_TIMES):
            spans[label] = {
                "seconds": round(_TIMES[label], 6),
                "calls": _COUNTS.get(label, 0),
            }
        return {
            "schema_version": SCHEMA,
            "enabled": enabled(),
            "spans": spans,
            "counters": dict(sorted(_NOTES.items())),
        }
