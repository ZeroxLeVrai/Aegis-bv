"""Orchestrateur méta-cognitif Omega (Aegis-bv Omega, module 1/20).

Boucle fermée : Diagnostic -> Stratégie -> Génération -> Juge -> Mémoire.

INVARIANTS ABSOLUS (fail-closed) :
  * Ce module est un GENERATEUR de stratégies, JAMAIS un juge. Il ne contient
    aucune logique de preuve et n'appelle ni Lean ni Bitwuzla directement.
  * Les statuts OK / PROVED ne sont relayés qu'après validation stricte de
    l'évidence (176 lanes, Bitwuzla, Lean, axiomes autorisés, artefact réel
    haché, liaison SHA-256 à la paire exacte). La porte ne peut que DEGRADER.
  * Le statut brut du juge est conservé verbatim dans les essais : un
    diagnostic n'altère jamais un statut.
  * Outils absents => NOT_PROVED / tool_missing, sans simulation.
  * Python stdlib pur ; commentaires en français ; identifiants, statuts,
    diagnostics et clés JSON en anglais.
"""
from __future__ import annotations

import hashlib
import importlib
import json
import math
import os
import random
import shutil
import tempfile
import time
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, List, Optional, Tuple

__all__ = [
    "ALLOWED_WIDTHS", "REQUIRED_LANES", "ALLOWED_AXIOMS", "SUCCESS_STATUSES",
    "AdapterSet", "BrainBudget", "OmegaBrain", "build_default_adapters",
    "budget_from_mapping", "canonical_json", "check_evidence", "run_omega_brain",
    "select_strategy", "sha256_text", "verify_audit_chain",
]

ALLOWED_WIDTHS: Tuple[int, ...] = (8, 16, 32, 64, 128)
REQUIRED_LANES: int = 176
ALLOWED_AXIOMS = frozenset(
    {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool", "Lean.trustCompiler"}
)
SUCCESS_STATUSES = frozenset({"OK", "PROVED"})
ALLOWED_PROOF_KINDS = frozenset({"bv_decide", "toNat_omega"})

SCHEMA_VERSION = 1
MAX_IR_CHARS = 65536
MAX_SLICES = 64
MAX_DIAGNOSTICS = 256
MAX_MEMORY_BYTES = 1 << 20
MAX_ARTIFACT_BYTES = 64 << 20
MAX_STRATEGIES = 64
MAX_FAILURE_CODES = 256
MAX_COUNT = 10 ** 9
GENERATOR_FAILURE_LIMIT = 3
JUDGE_ERROR_LIMIT = 3
HARD_MAX_ROUNDS = 64
HARD_MAX_CANDIDATES = 4096
HARD_MAX_PER_ROUND = 64
HARD_MAX_WALL_SECONDS = 3600.0

DIAGNOSIS_BIAS: Dict[str, Tuple[str, ...]] = {
    "timeout": ("egraph",), "sat_timeout": ("egraph",),
    "proof_timeout": ("smt",), "width_mismatch": ("smt",),
}
_BIAS_BONUS = 0.25


# ---------------------------------------------------------------------------
# Utilitaires purs.
# ---------------------------------------------------------------------------
def sha256_text(text: str) -> str:
    """Empreinte SHA-256 hexadécimale d'un texte UTF-8."""
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def canonical_json(obj: Any) -> str:
    """JSON canonique déterministe pour la chaîne d'audit."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=True, allow_nan=False)


def _is_count(value: Any) -> bool:
    """Entier de comptage valide (bool exclu)."""
    return isinstance(value, int) and not isinstance(value, bool) and 0 <= value <= MAX_COUNT


def _valid_ir(text: Any) -> Optional[str]:
    """Valide un texte IR ; retourne un code de rejet ou None."""
    if not isinstance(text, str):
        return "input_rejected:type"
    if not 1 <= len(text) <= MAX_IR_CHARS:
        return "input_rejected:size"
    for ch in text:
        code = ord(ch)
        if code in (9, 10, 13):
            continue
        if code < 32 or code > 126:
            return "input_rejected:charset"
    return None


def _default_tool_probe(name: str) -> bool:
    """Sonde la présence d'un outil sans jamais l'exécuter."""
    return shutil.which(name) is not None


def _hash_file(path: str) -> Tuple[Optional[str], Optional[str]]:
    """Hache un artefact par blocs ; retourne (hash, code_rejet)."""
    try:
        if not os.path.isfile(path):
            return None, "artifact_missing"
        size = os.path.getsize(path)
        if size <= 0:
            return None, "artifact_empty"
        if size > MAX_ARTIFACT_BYTES:
            return None, "artifact_too_large"
        digest = hashlib.sha256()
        with open(path, "rb") as handle:
            while True:
                chunk = handle.read(1 << 16)
                if not chunk:
                    break
                digest.update(chunk)
        return digest.hexdigest(), None
    except OSError:
        return None, "artifact_unreadable"


# ---------------------------------------------------------------------------
# Budgets (anti-explosion).
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class BrainBudget:
    """Budget borné ; les plafonds durs sont non négociables."""
    max_rounds: int = 8
    max_candidates: int = 64
    max_candidates_per_round: int = 16
    max_wall_seconds: float = 30.0

    def clamped(self) -> Tuple["BrainBudget", List[str]]:
        """Retourne un budget plafonné et les diagnostics de bornage."""
        diags: List[str] = []
        rounds, candidates = self.max_rounds, self.max_candidates
        per_round, wall = self.max_candidates_per_round, self.max_wall_seconds
        if not _is_count(rounds) or rounds < 1:
            rounds, _ = 8, diags.append("budget_invalid:max_rounds")
        if not _is_count(candidates) or candidates < 1:
            candidates, _ = 64, diags.append("budget_invalid:max_candidates")
        if not _is_count(per_round) or per_round < 1:
            per_round, _ = 16, diags.append("budget_invalid:max_candidates_per_round")
        if not isinstance(wall, (int, float)) or isinstance(wall, bool) or not math.isfinite(wall) or wall <= 0:
            wall, _ = 30.0, diags.append("budget_invalid:max_wall_seconds")
        if rounds > HARD_MAX_ROUNDS:
            rounds, _ = HARD_MAX_ROUNDS, diags.append("budget_clamped:max_rounds")
        if candidates > HARD_MAX_CANDIDATES:
            candidates, _ = HARD_MAX_CANDIDATES, diags.append("budget_clamped:max_candidates")
        if per_round > HARD_MAX_PER_ROUND:
            per_round, _ = HARD_MAX_PER_ROUND, diags.append("budget_clamped:max_candidates_per_round")
        if wall > HARD_MAX_WALL_SECONDS:
            wall, _ = HARD_MAX_WALL_SECONDS, diags.append("budget_clamped:max_wall_seconds")
        return BrainBudget(rounds, candidates, min(per_round, candidates), float(wall)), diags


def budget_from_mapping(mapping: Any, base: Optional[BrainBudget] = None) -> Tuple[BrainBudget, List[str]]:
    """Construit un budget depuis un dict ; valeurs invalides ignorées."""
    ref = base if base is not None else BrainBudget()
    diags: List[str] = []
    if not isinstance(mapping, dict):
        return ref, ["budget_invalid:resources_mapping"]
    fields: Dict[str, Any] = {
        "max_rounds": ref.max_rounds, "max_candidates": ref.max_candidates,
        "max_candidates_per_round": ref.max_candidates_per_round,
        "max_wall_seconds": ref.max_wall_seconds,
    }
    for key in fields:
        if key not in mapping:
            continue
        value = mapping[key]
        if key == "max_wall_seconds":
            if isinstance(value, (int, float)) and not isinstance(value, bool) and math.isfinite(value) and value > 0:
                fields[key] = float(value)
            else:
                diags.append("budget_invalid:" + key)
        elif _is_count(value) and value >= 1:
            fields[key] = value
        else:
            diags.append("budget_invalid:" + key)
    return BrainBudget(**fields), diags


# ---------------------------------------------------------------------------
# Adaptateurs : contrat strict, dégradation fail-soft si API absente.
# ---------------------------------------------------------------------------
@dataclass
class AdapterSet:
    """Adaptateurs injectables ; tout est optionnel sauf le juge."""
    judge: Optional[Callable[[str, str, int], Dict[str, Any]]] = None
    generators: Dict[str, Callable[..., Any]] = field(default_factory=dict)
    diagnose: Optional[Callable[[str, int], Any]] = None
    slicer: Optional[Callable[[str, int], Any]] = None
    budget_provider: Optional[Callable[[], Any]] = None


def _probe(module_name: str, names: Tuple[str, ...]) -> Tuple[Optional[Callable[..., Any]], List[str]]:
    """Sonde un module frère ; absence => None + diagnostic, jamais d'exception."""
    try:
        module = importlib.import_module(module_name)
    except Exception:
        return None, ["module_missing:" + module_name]
    for name in names:
        fn = getattr(module, name, None)
        if callable(fn):
            return fn, []
    return None, ["api_missing:" + module_name]


def build_default_adapters(judge: Optional[Callable[[str, str, int], Dict[str, Any]]] = None
                           ) -> Tuple[AdapterSet, List[str]]:
    """Sonde les modules frères ; aucune substitution silencieuse."""
    diags: List[str] = []
    generators: Dict[str, Callable[..., Any]] = {}
    for strategy, module, names in (
        ("egraph", "aegis_bv.egraph", ("rewrite_candidates", "generate_candidates", "saturate_and_extract")),
        ("smt", "aegis_bv.smt_synth", ("synthesize_candidates", "synthesize", "generate_candidates")),
    ):
        fn, d = _probe(module, names)
        diags.extend(d)
        if fn is not None:
            generators[strategy] = fn
    diagnose_fn, d3 = _probe("aegis_bv.diagnose", ("diagnose_source", "diagnose", "run_diagnosis"))
    slicer_fn, d4 = _probe("aegis_bv.slicer", ("slice_program", "slice_source", "slice"))
    resources_fn, d5 = _probe("aegis_bv.resources", ("default_budget", "get_budget", "brain_budget"))
    diags.extend(d3 + d4 + d5)
    return AdapterSet(judge, generators, diagnose_fn, slicer_fn, resources_fn), diags


def _normalize_candidates(raw: Any, limit: int) -> List[str]:
    """Normalise une sortie de générateur en liste de textes IR bornée."""
    out: List[str] = []
    if isinstance(raw, (list, tuple)):
        for item in raw:
            if len(out) >= limit:
                break
            if isinstance(item, str):
                out.append(item)
            elif isinstance(item, dict):
                for key in ("ir", "candidate", "text", "program"):
                    value = item.get(key)
                    if isinstance(value, str):
                        out.append(value)
                        break
    return out


# ---------------------------------------------------------------------------
# Mémoire persistante, schéma strict, écriture atomique.
# ---------------------------------------------------------------------------
def _validate_memory(data: Any) -> Tuple[Dict[str, Dict[str, int]], Dict[str, int]]:
    """Valide strictement la mémoire ; lève ValueError si corrompue."""
    if not isinstance(data, dict) or data.get("schema_version") != SCHEMA_VERSION:
        raise ValueError("memory_schema")
    raw_strategies, raw_codes = data.get("strategies"), data.get("failure_codes")
    if not isinstance(raw_strategies, dict) or not isinstance(raw_codes, dict):
        raise ValueError("memory_types")
    if len(raw_strategies) > MAX_STRATEGIES or len(raw_codes) > MAX_FAILURE_CODES:
        raise ValueError("memory_size")
    strategies: Dict[str, Dict[str, int]] = {}
    for name, entry in raw_strategies.items():
        if not isinstance(name, str) or not 1 <= len(name) <= 64 or not isinstance(entry, dict):
            raise ValueError("memory_strategy")
        trials, successes = entry.get("trials"), entry.get("successes")
        if not _is_count(trials) or not _is_count(successes) or successes > trials:
            raise ValueError("memory_counters")
        strategies[name] = {"trials": trials, "successes": successes}
    codes: Dict[str, int] = {}
    for code, count in raw_codes.items():
        if not isinstance(code, str) or not 1 <= len(code) <= 128 or not _is_count(count):
            raise ValueError("memory_failure_code")
        codes[code] = count
    return strategies, codes


def load_memory(path: Optional[str]) -> Tuple[Dict[str, Dict[str, int]], Dict[str, int], List[str]]:
    """Charge la mémoire ; corruption => réinitialisation + diagnostic."""
    if path is None:
        return {}, {}, []
    try:
        if os.path.getsize(path) > MAX_MEMORY_BYTES:
            return {}, {}, ["memory_reset:oversized"]
        with open(path, "r", encoding="utf-8") as handle:
            data = json.load(handle)
        strategies, codes = _validate_memory(data)
        return strategies, codes, []
    except FileNotFoundError:
        return {}, {}, []
    except (OSError, ValueError, json.JSONDecodeError):
        return {}, {}, ["memory_reset:corrupt"]


def save_memory(path: Optional[str], strategies: Dict[str, Dict[str, int]],
                codes: Dict[str, int]) -> List[str]:
    """Écrit atomiquement (tempfile + os.replace) ; fail-soft."""
    if path is None:
        return []
    tmp_path: Optional[str] = None
    status: List[str] = []
    try:
        directory = os.path.dirname(os.path.abspath(path))
        os.makedirs(directory, exist_ok=True)
        payload = canonical_json({"schema_version": SCHEMA_VERSION,
                                  "strategies": strategies, "failure_codes": codes})
        fd, tmp_path = tempfile.mkstemp(dir=directory, prefix=".omega_brain_", suffix=".tmp")
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            handle.write(payload)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(tmp_path, path)
        tmp_path = None
    except OSError:
        status = ["memory_save_failed"]
    finally:
        # Pas de `return` dans un `finally` (SyntaxWarning Python 3.14) :
        # le statut transitte par la variable, le return est hors du bloc.
        if tmp_path is not None:
            try:
                os.unlink(tmp_path)
            except OSError:
                status = ["memory_save_failed", "memory_tmp_cleanup_failed"]
    return status


# ---------------------------------------------------------------------------
# Bandit UCB1 déterministe (côté générateur uniquement).
# ---------------------------------------------------------------------------
def select_strategy(available: List[str], stats: Dict[str, Dict[str, int]],
                    codes: List[str]) -> str:
    """UCB1 + démarrage à froid + biais de diagnostic + départage lexico."""
    ordered = sorted(available)
    for name in ordered:
        if stats.get(name, {}).get("trials", 0) == 0:
            return name
    total = max(sum(stats.get(n, {}).get("trials", 0) for n in ordered), 1)
    biased = set()
    for code in codes:
        biased.update(DIAGNOSIS_BIAS.get(code, ()))
    best_name, best_score = ordered[0], float("-inf")
    for name in ordered:
        entry = stats.get(name, {"trials": 0, "successes": 0})
        trials = max(entry.get("trials", 0), 1)
        score = entry.get("successes", 0) / trials + math.sqrt(2.0 * math.log(total) / trials)
        if name in biased:
            score += _BIAS_BONUS
        if score > best_score:
            best_score, best_name = score, name
    return best_name


# ---------------------------------------------------------------------------
# Porte d'évidence : ne peut que dégrader, jamais promouvoir.
# ---------------------------------------------------------------------------
def check_evidence(verdict: Dict[str, Any], source: str, candidate: str, width: int,
                   tools: Dict[str, bool]) -> Tuple[bool, List[str], Optional[str]]:
    """Valide l'évidence d'un verdict successif ; (ok, rejets, hash_artefact)."""
    reasons: List[str] = []
    if not tools.get("lean", False):
        reasons.append("lean_missing")
    if not tools.get("bitwuzla", False):
        reasons.append("bitwuzla_missing")
    if verdict.get("source_sha256") != sha256_text(source):
        reasons.append("binding_source")
    if verdict.get("candidate_sha256") != sha256_text(candidate):
        reasons.append("binding_candidate")
    if verdict.get("width") != width:
        reasons.append("binding_width")

    diff = verdict.get("diff_check")
    if not isinstance(diff, dict):
        reasons.append("diff_check_missing")
    else:
        if diff.get("lanes") != REQUIRED_LANES:
            reasons.append("lanes_mismatch")
        if diff.get("passed") is not True:
            reasons.append("diff_check_failed")

    bw = verdict.get("bitwuzla")
    if not isinstance(bw, dict):
        reasons.append("bitwuzla_missing_field")
    elif bw.get("passed") is not True:
        reasons.append("bitwuzla_failed")

    lean = verdict.get("lean")
    computed: Optional[str] = None
    if not isinstance(lean, dict):
        reasons.append("lean_missing_field")
    else:
        if lean.get("passed") is not True:
            reasons.append("lean_not_passed")
        if lean.get("kind") not in ALLOWED_PROOF_KINDS:
            reasons.append("kind_invalid")
        if lean.get("sorry_free") is not True:
            reasons.append("sorry_present")
        axioms = lean.get("axioms")
        if not isinstance(axioms, list) or len(axioms) > 16 or not all(isinstance(a, str) for a in axioms):
            reasons.append("axioms_invalid")
        elif not frozenset(axioms).issubset(ALLOWED_AXIOMS):
            reasons.append("axioms_forbidden")
        proof_path = lean.get("proof_path")
        expected = lean.get("proof_sha256")
        if not isinstance(proof_path, str) or not proof_path:
            reasons.append("proof_path_missing")
        elif not isinstance(expected, str) or len(expected) != 64:
            reasons.append("proof_hash_missing")
        else:
            computed, artifact_reason = _hash_file(proof_path)
            if artifact_reason is not None:
                reasons.append(artifact_reason)
            elif expected.lower() != computed:
                reasons.append("artifact_hash_mismatch")
    return (not reasons), reasons, computed


# ---------------------------------------------------------------------------
# État de run et chaîne d'audit.
# ---------------------------------------------------------------------------
@dataclass
class _RunState:
    """État mutable ; chaîne d'audit tamper-evident."""
    diags: List[str] = field(default_factory=list)
    trials: List[Dict[str, Any]] = field(default_factory=list)
    audit_head: str = "0" * 64
    rounds_used: int = 0
    candidates_generated: int = 0
    candidates_judged: int = 0
    duplicates_skipped: int = 0
    deadline_hit: bool = False
    judge_error_streak: int = 0
    judge_abort: bool = False
    verified: bool = False
    relayed_status: Optional[str] = None
    best_candidate: Optional[str] = None
    evidence: Optional[Dict[str, Any]] = None

    def diag(self, code: str) -> None:
        if code not in self.diags and len(self.diags) < MAX_DIAGNOSTICS:
            self.diags.append(code)

    def add_trial(self, entry: Dict[str, Any]) -> None:
        payload = self.audit_head + canonical_json(entry)
        entry_hash = hashlib.sha256(payload.encode("utf-8")).hexdigest()
        entry["entry_hash"] = entry_hash
        self.audit_head = entry_hash
        self.trials.append(entry)


# ---------------------------------------------------------------------------
# Orchestrateur.
# ---------------------------------------------------------------------------
class OmegaBrain:
    """Orchestrateur fail-closed ; ne juge jamais lui-même."""

    def __init__(self, adapters: AdapterSet, budget: Optional[BrainBudget] = None,
                 memory_path: Optional[str] = None, seed: int = 0,
                 clock: Optional[Callable[[], float]] = None,
                 wall_clock: Optional[Callable[[], float]] = None,
                 tool_probe: Optional[Callable[[str], bool]] = None) -> None:
        self._adapters = adapters
        self._budget = budget if budget is not None else BrainBudget()
        self._memory_path = memory_path
        self._seed = seed if _is_count(seed) else 0
        self._clock = clock if clock is not None else time.monotonic
        self._wall_clock = wall_clock if wall_clock is not None else time.time
        self._tool_probe = tool_probe if tool_probe is not None else _default_tool_probe

    def _probe_tools(self, state: _RunState) -> Dict[str, bool]:
        tools: Dict[str, bool] = {}
        for name in ("lean", "bitwuzla"):
            try:
                tools[name] = bool(self._tool_probe(name))
            except Exception:
                tools[name] = False
                state.diag("tool_probe_error:" + name)
        return tools

    def _collect_hints(self, source: str, width: int, state: _RunState) -> Tuple[Dict[str, Any], List[str]]:
        """Diagnostic + tranches : purement côté générateur, fail-soft."""
        codes: List[str] = []
        hints: Dict[str, Any] = {}
        if self._adapters.diagnose is not None:
            try:
                raw = self._adapters.diagnose(source, width)
                if isinstance(raw, dict):
                    raw_codes = raw.get("codes", [])
                    if isinstance(raw_codes, list):
                        codes = [c for c in raw_codes if isinstance(c, str) and 1 <= len(c) <= 128][:64]
                    if isinstance(raw.get("hints"), dict):
                        hints["diagnosis"] = raw["hints"]
                else:
                    state.diag("diagnose_invalid_output")
            except Exception as exc:
                state.diag("diagnose_exception:" + type(exc).__name__)
        if self._adapters.slicer is not None:
            try:
                raw_slices = self._adapters.slicer(source, width)
                slices: List[str] = []
                if isinstance(raw_slices, (list, tuple)):
                    for item in raw_slices:
                        if len(slices) >= MAX_SLICES:
                            break
                        text = item if isinstance(item, str) else (item.get("source") if isinstance(item, dict) else None)
                        if isinstance(text, str) and _valid_ir(text) is None:
                            slices.append(text)
                if slices:
                    hints["slices"] = slices
            except Exception as exc:
                state.diag("slicer_exception:" + type(exc).__name__)
        hints["codes"] = codes
        return hints, codes

    def _finalize(self, state: _RunState, outcome: str, status: str, reason: str,
                  width: Any, start: float, budget: BrainBudget,
                  tools: Dict[str, bool], memory_info: Dict[str, Any]) -> Dict[str, Any]:
        elapsed = max(0.0, round(self._clock() - start, 6))
        return {
            "schema_version": SCHEMA_VERSION, "module": "omega_brain",
            "outcome": outcome, "status": status, "reason": reason,
            "width": width, "lanes": REQUIRED_LANES, "seed": self._seed,
            "rounds": state.rounds_used,
            "candidates_generated": state.candidates_generated,
            "candidates_judged": state.candidates_judged,
            "trials": state.trials, "best_candidate": state.best_candidate,
            "evidence": state.evidence, "diagnostics": state.diags,
            "tools": {
                "lean": tools.get("lean", False), "bitwuzla": tools.get("bitwuzla", False),
                "generators": sorted(self._adapters.generators),
                "diagnose": self._adapters.diagnose is not None,
                "slicer": self._adapters.slicer is not None,
                "resources": self._adapters.budget_provider is not None,
            },
            "budget": {
                "max_rounds": budget.max_rounds, "max_candidates": budget.max_candidates,
                "max_candidates_per_round": budget.max_candidates_per_round,
                "max_wall_seconds": budget.max_wall_seconds,
                "rounds_used": state.rounds_used,
                "candidates_generated": state.candidates_generated,
                "candidates_judged": state.candidates_judged,
                "duplicates_skipped": state.duplicates_skipped,
                "deadline_hit": state.deadline_hit, "elapsed_s": elapsed,
            },
            "memory": memory_info, "audit_head": state.audit_head, "elapsed_s": elapsed,
        }

    def run(self, source_ir: str, width: int) -> Dict[str, Any]:
        """Boucle fermée ; retourne un rapport fail-closed."""
        start = self._clock()
        state = _RunState()
        budget, clamp_diags = self._budget.clamped()
        for code in clamp_diags:
            state.diag(code)
        tools = self._probe_tools(state)
        memory_info: Dict[str, Any] = {"path": self._memory_path, "loaded": False, "saved": False, "strategies": {}}
        stats: Dict[str, Dict[str, int]] = {}
        failure_codes: Dict[str, int] = {}

        def done(outcome: str, status: str, reason: str) -> Dict[str, Any]:
            return self._finalize(state, outcome, status, reason, width, start, budget, tools, memory_info)

        if not isinstance(width, int) or isinstance(width, bool) or width not in ALLOWED_WIDTHS:
            state.diag("input_rejected:width")
            return done("input_rejected", "REJECTED", "input_rejected")
        ir_reason = _valid_ir(source_ir)
        if ir_reason is not None:
            state.diag(ir_reason)
            return done("input_rejected", "REJECTED", "input_rejected")
        if self._adapters.judge is None:
            state.diag("judge_unavailable")
            return done("judge_unavailable", "UNAVAILABLE", "judge_unavailable")
        missing = [n for n in ("lean", "bitwuzla") if not tools.get(n, False)]
        if missing:
            for name in missing:
                state.diag("tool_missing:" + name)
            return done("not_proved", "NOT_PROVED", "tool_missing")
        available = sorted(self._adapters.generators)
        if not available:
            state.diag("no_generator")
            return done("not_proved", "NOT_PROVED", "no_generator")

        try:
            hints, codes = self._collect_hints(source_ir, width, state)
            stats, failure_codes, memory_diags = load_memory(self._memory_path)
            for code in memory_diags:
                state.diag(code)
            memory_info["loaded"] = self._memory_path is not None
            deadline = start + budget.max_wall_seconds
            seen: set = set()
            generator_failures: Dict[str, int] = {}
            source_hash = sha256_text(source_ir)

            for round_index in range(budget.max_rounds):
                if self._clock() >= deadline:
                    state.deadline_hit = True
                    state.diag("deadline_reached")
                    break
                if state.candidates_judged >= budget.max_candidates or not available:
                    break
                state.rounds_used += 1
                strategy = select_strategy(available, stats, codes)
                limit = min(budget.max_candidates_per_round,
                            budget.max_candidates - state.candidates_judged)
                rng = random.Random(self._seed + round_index)
                try:
                    raw = self._adapters.generators[strategy](source_ir, width, limit, rng, hints)
                except Exception as exc:
                    state.diag("generator_exception:" + strategy + ":" + type(exc).__name__)
                    generator_failures[strategy] = generator_failures.get(strategy, 0) + 1
                    entry = stats.setdefault(strategy, {"trials": 0, "successes": 0})
                    entry["trials"] = min(entry["trials"] + 1, MAX_COUNT)
                    if generator_failures[strategy] >= GENERATOR_FAILURE_LIMIT:
                        available.remove(strategy)
                        state.diag("generator_disabled:" + strategy)
                    continue
                candidates = _normalize_candidates(raw, limit)
                state.candidates_generated += len(candidates)
                for candidate in candidates:
                    if self._clock() >= deadline:
                        state.deadline_hit = True
                        state.diag("deadline_reached")
                        break
                    if state.candidates_judged >= budget.max_candidates:
                        break
                    if _valid_ir(candidate) is not None:
                        state.diag("candidate_rejected:format")
                        continue
                    if candidate == source_ir:
                        state.diag("candidate_skipped:identity")
                        continue
                    candidate_hash = sha256_text(candidate)
                    if candidate_hash in seen:
                        state.duplicates_skipped += 1
                        continue
                    seen.add(candidate_hash)
                    t0 = self._clock()
                    try:
                        verdict = self._adapters.judge(source_ir, candidate, width)
                    except Exception as exc:
                        state.diag("judge_exception:" + type(exc).__name__)
                        state.judge_error_streak += 1
                        state.candidates_judged += 1
                        state.add_trial({
                            "index": state.candidates_judged, "round": round_index,
                            "strategy": strategy, "candidate_sha256": candidate_hash,
                            "judge_status": "ERROR", "evidence_valid": False,
                            "evidence_rejections": [], "duration_s": round(self._clock() - t0, 6),
                        })
                        entry = stats.setdefault(strategy, {"trials": 0, "successes": 0})
                        entry["trials"] = min(entry["trials"] + 1, MAX_COUNT)
                        if state.judge_error_streak >= JUDGE_ERROR_LIMIT:
                            state.judge_abort = True
                            state.diag("judge_failure_abort")
                            break
                        continue
                    state.judge_error_streak = 0
                    duration = round(self._clock() - t0, 6)
                    if not isinstance(verdict, dict):
                        state.diag("judge_invalid_verdict")
                        judge_status, evidence_valid, rejections, computed = "INVALID_VERDICT", False, ["invalid_verdict"], None
                    else:
                        judge_status = verdict.get("status")
                        if not isinstance(judge_status, str):
                            judge_status = "INVALID_VERDICT"
                        evidence_valid, rejections, computed = False, [], None
                        if judge_status in SUCCESS_STATUSES:
                            evidence_valid, rejections, computed = check_evidence(
                                verdict, source_ir, candidate, width, tools)
                            for reason_code in rejections:
                                state.diag("evidence_rejected:" + reason_code)
                    state.candidates_judged += 1
                    state.add_trial({
                        "index": state.candidates_judged, "round": round_index,
                        "strategy": strategy, "candidate_sha256": candidate_hash,
                        "judge_status": judge_status, "evidence_valid": evidence_valid,
                        "evidence_rejections": rejections[:8], "duration_s": duration,
                    })
                    entry = stats.setdefault(strategy, {"trials": 0, "successes": 0})
                    entry["trials"] = min(entry["trials"] + 1, MAX_COUNT)
                    if evidence_valid:
                        entry["successes"] = min(entry["successes"] + 1, MAX_COUNT)
                        state.verified = True
                        state.relayed_status = judge_status
                        state.best_candidate = candidate
                        lean_copy = dict(verdict["lean"])
                        if computed is not None:
                            lean_copy["proof_sha256"] = computed
                        state.evidence = {
                            "status": judge_status, "width": width, "lanes": REQUIRED_LANES,
                            "source_sha256": source_hash, "candidate_sha256": candidate_hash,
                            "diff_check": dict(verdict["diff_check"]),
                            "bitwuzla": dict(verdict["bitwuzla"]), "lean": lean_copy,
                        }
                        break
                    for code in codes:
                        failure_codes[code] = min(failure_codes.get(code, 0) + 1, MAX_COUNT)
                        if len(failure_codes) > MAX_FAILURE_CODES:
                            failure_codes.pop(next(iter(failure_codes)))
                if state.verified or state.judge_abort:
                    break

            if state.verified:
                reason = "verified"
            elif state.judge_abort:
                reason = "judge_failure"
            elif state.candidates_judged == 0:
                reason = "no_candidate" if state.candidates_generated == 0 else "no_judgeable_candidate"
            # budget_exhausted : le plafond de candidats n'« interrompt » un
            # travail en cours que s'il s'étend sur PLUSIEURS rondes
            # (max_candidates > max_candidates_per_round). Quand le plafond
            # tient dans une seule ronde, son épuisement signifie que TOUTE
            # la population de candidats a été jugée : all_candidates_failed.
            # La deadline, elle, tronque toujours.
            elif state.deadline_hit or (
                    state.candidates_judged >= budget.max_candidates
                    and budget.max_candidates > budget.max_candidates_per_round):
                reason = "budget_exhausted"
            else:
                reason = "all_candidates_failed"

            save_diags = save_memory(self._memory_path, stats, failure_codes)
            for code in save_diags:
                state.diag(code)
            memory_info["saved"] = self._memory_path is not None and not save_diags
            memory_info["strategies"] = {n: dict(e) for n, e in stats.items()}

            if state.verified:
                return done("verified", state.relayed_status or "NOT_PROVED", reason)
            return done("not_proved", "NOT_PROVED", reason)
        except Exception as exc:
            state.diag("internal_error:" + type(exc).__name__)
            return done("internal_error", "ERROR", "internal_error")


def verify_audit_chain(report: Dict[str, Any]) -> Tuple[bool, List[str]]:
    """Re-vérifie la chaîne d'audit d'un rapport (pur, sans I/O)."""
    head = "0" * 64
    trials = report.get("trials", [])
    if not isinstance(trials, list):
        return False, ["audit_trials_type"]
    for trial in trials:
        if not isinstance(trial, dict):
            return False, ["audit_trial_type"]
        entry = {k: v for k, v in trial.items() if k != "entry_hash"}
        expected = hashlib.sha256((head + canonical_json(entry)).encode("utf-8")).hexdigest()
        if trial.get("entry_hash") != expected:
            return False, ["audit_chain_broken"]
        head = expected
    if report.get("audit_head") != head:
        return False, ["audit_head_mismatch"]
    return True, []


def run_omega_brain(source_ir: str, width: int, *,
                    judge: Callable[[str, str, int], Dict[str, Any]],
                    budget: Optional[BrainBudget] = None,
                    memory_path: Optional[str] = None, seed: int = 0,
                    tool_probe: Optional[Callable[[str], bool]] = None,
                    clock: Optional[Callable[[], float]] = None,
                    wall_clock: Optional[Callable[[], float]] = None) -> Dict[str, Any]:
    """Point d'entrée pratique : adaptateurs par défaut + juge injecté."""
    adapters, build_diags = build_default_adapters(judge=judge)
    brain = OmegaBrain(adapters, budget=budget, memory_path=memory_path, seed=seed,
                       clock=clock, wall_clock=wall_clock, tool_probe=tool_probe)
    report = brain.run(source_ir, width)
    merged = list(build_diags)
    for code in report["diagnostics"]:
        if code not in merged and len(merged) < MAX_DIAGNOSTICS:
            merged.append(code)
    report["diagnostics"] = merged
    return report