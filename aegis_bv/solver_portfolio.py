"""Course SAT bornée pour l’équivalence scalaire, avec repli Bitwuzla."""

from __future__ import annotations

import os
import shlex
import shutil
import signal
import subprocess
import threading
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

try:
    from .ir import (SHIFTS, ICMPS, SELECT, prog_on_tests, shift_amt,
                     validate_regs)
except ImportError:
    from ir import (SHIFTS, ICMPS, SELECT, prog_on_tests, shift_amt,
                    validate_regs)


class PortfolioUnavailable(ValueError):
    pass


class _Cnf:
    def __init__(self):
        self.clauses = []
        self.variables = 0

    def var(self):
        self.variables += 1
        return self.variables

    def clause(self, *literals):
        values = set()
        for literal in literals:
            if literal is True:
                return
            if literal is False:
                continue
            if -literal in values:
                return
            values.add(literal)
        self.clauses.append(tuple(values))
        if len(self.clauses) > 200000:
            raise PortfolioUnavailable("CNF too large")

    def neg(self, value):
        if isinstance(value, bool):
            return not value
        return -value

    def and_(self, left, right):
        if left is False or right is False:
            return False
        if left is True:
            return right
        if right is True or left == right:
            return left
        if left == -right:
            return False
        out = self.var()
        self.clause(-left, -right, out)
        self.clause(left, -out)
        self.clause(right, -out)
        return out

    def or_(self, left, right):
        if left is True or right is True:
            return True
        if left is False:
            return right
        if right is False or left == right:
            return left
        if left == -right:
            return True
        return self.neg(self.and_(self.neg(left), self.neg(right)))

    def xor(self, left, right):
        if left is False:
            return right
        if right is False:
            return left
        if left is True:
            return self.neg(right)
        if right is True:
            return self.neg(left)
        if left == right:
            return False
        if left == -right:
            return True
        out = self.var()
        self.clause(left, right, -out)
        self.clause(-left, -right, -out)
        self.clause(left, -right, out)
        self.clause(-left, right, out)
        return out

    def mux(self, condition, when_true, when_false):
        if condition is True:
            return when_true
        if condition is False:
            return when_false
        if when_true == when_false:
            return when_true
        return self.or_(self.and_(condition, when_true),
                        self.and_(self.neg(condition), when_false))

    def add(self, left, right, carry=False):
        result = []
        for a, b in zip(left, right):
            ab = self.xor(a, b)
            result.append(self.xor(ab, carry))
            carry = self.or_(self.and_(a, b), self.and_(carry, ab))
        return result

    def multiply(self, left, right):
        result = [False] * len(left)
        for index, bit in enumerate(right):
            if bit is False:
                continue
            row = [False] * index + [self.and_(a, bit) for a in left]
            row = row[:len(left)]
            result = self.add(result, row)
        return result

    def reduce_or(self, bits):
        result = False
        for bit in bits:
            result = self.or_(result, bit)
        return result

    def reduce_and(self, bits):
        result = True
        for bit in bits:
            result = self.and_(result, bit)
        return result

    def unsigned_less(self, left, right):
        less = False
        equal = True
        for a, b in zip(reversed(left), reversed(right)):
            less = self.or_(less, self.and_(equal, self.and_(self.neg(a), b)))
            equal = self.and_(equal, self.neg(self.xor(a, b)))
        return less

    def text(self):
        lines = [f"p cnf {self.variables} {len(self.clauses)}"]
        lines.extend(" ".join(str(lit) for lit in clause) + " 0"
                     for clause in self.clauses)
        return "\n".join(lines) + "\n"


def _bits(value, width):
    return [bool((value >> index) & 1) for index in range(width)]


def encode_equivalence(cand_prog, spec_prog, consts, n_inputs,
                       spec_consts=None, width=64):
    if width not in (8, 16, 32, 64) or not 1 <= n_inputs <= 6:
        raise PortfolioUnavailable("unsupported scalar width or arity")
    if not cand_prog or not spec_prog:
        raise PortfolioUnavailable("empty IR program")
    if len(cand_prog) + len(spec_prog) > 60:
        raise PortfolioUnavailable("CNF size budget")
    spec_consts = consts if spec_consts is None else spec_consts
    try:
        validate_regs(cand_prog, consts, n_inputs)
        validate_regs(spec_prog, spec_consts, n_inputs)
    except (ValueError, IndexError, TypeError, KeyError) as exc:
        raise PortfolioUnavailable(f"invalid IR: {exc}")
    cnf = _Cnf()
    inputs = [[cnf.var() for _ in range(width)] for _ in range(n_inputs)]

    def evaluate(prog, constants):
        regs = list(inputs) + [_bits(value, width) for value in constants]
        for inst in prog:
            op, r1, r2, r3 = inst[:4]
            a, b = regs[r1], regs[r2]
            if op in ("add", "sub", "mul", "xor", "and", "or"):
                if op == "add":
                    value = cnf.add(a, b)
                elif op == "sub":
                    value = cnf.add(a, [cnf.neg(bit) for bit in b], True)
                elif op == "mul":
                    value = cnf.multiply(a, b)
                elif op == "xor":
                    value = [cnf.xor(x, y) for x, y in zip(a, b)]
                elif op == "and":
                    value = [cnf.and_(x, y) for x, y in zip(a, b)]
                else:
                    value = [cnf.or_(x, y) for x, y in zip(a, b)]
            elif op in SHIFTS:
                constant_index = r2 - n_inputs
                if not 0 <= constant_index < len(constants):
                    raise PortfolioUnavailable("shift amount must be constant")
                amount = shift_amt(inst, constants, n_inputs, width) & (width - 1)
                if op == "shl":
                    value = [False] * amount + a[:width - amount] if amount else list(a)
                elif op == "lshr":
                    value = a[amount:] + [False] * amount if amount else list(a)
                elif op == "ashr":
                    value = a[amount:] + [a[-1]] * amount if amount else list(a)
                elif op == "rotl":
                    value = a[-amount:] + a[:-amount] if amount else list(a)
                else:
                    value = a[amount:] + a[:amount] if amount else list(a)
            elif op in ICMPS:
                if op == "icmpeq":
                    condition = cnf.reduce_and([cnf.neg(cnf.xor(x, y))
                                                for x, y in zip(a, b)])
                else:
                    if op == "icmpslt":
                        a = list(a)
                        b = list(b)
                        a[-1] = cnf.neg(a[-1])
                        b[-1] = cnf.neg(b[-1])
                    condition = cnf.unsigned_less(a, b)
                value = [condition] + [False] * (width - 1)
            elif op == SELECT:
                condition = cnf.reduce_or(a)
                value = [cnf.mux(condition, x, y) for x, y in zip(b, regs[r3])]
            else:
                raise PortfolioUnavailable(f"op unsupported: {op}")
            regs.append(value)
        return regs[-1]

    candidate = evaluate(cand_prog, consts)
    target = evaluate(spec_prog, spec_consts)
    difference = cnf.reduce_or([cnf.xor(a, b) for a, b in zip(candidate, target)])
    cnf.clause(difference)
    return cnf, inputs


def _command(solver, seed):
    env_name = {"kissat": "AEGIS_KISSAT_CMD",
                "cadical": "AEGIS_CADICAL_CMD"}.get(solver)
    if env_name is None:
        return None
    configured = os.environ.get(env_name)
    if configured:
        try:
            parts = shlex.split(configured)
        except ValueError:
            return None
        return [part.replace("{seed}", str(seed)) for part in parts] or None
    executable = shutil.which(solver)
    if executable is None:
        return None
    return [executable, "--seed", str(seed)]


def _kill_process(process):
    if process.poll() is not None:
        return
    try:
        if os.name == "posix":
            os.killpg(process.pid, signal.SIGKILL)
        else:
            process.kill()
    except (OSError, AttributeError):
        try:
            process.kill()
        except OSError:
            pass


def _kill_registered(registry, lock):
    with lock:
        processes = list(registry)
    for process in processes:
        _kill_process(process)


def _run(cnf, solver, seed, timeout_s, registry=None, registry_lock=None,
         cancel_event=None):
    command = _command(solver, seed)
    if not command or (cancel_event is not None and cancel_event.is_set()):
        return {"status": "UNAVAILABLE", "solver": solver}
    try:
        process = subprocess.Popen(
            command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, text=True,
            start_new_session=os.name == "posix")
    except (OSError, ValueError, subprocess.SubprocessError):
        return {"status": "ERROR", "solver": solver}
    if registry is not None and registry_lock is not None:
        with registry_lock:
            if cancel_event is not None and cancel_event.is_set():
                _kill_process(process)
                return {"status": "UNAVAILABLE", "solver": solver}
            registry.add(process)
    try:
        try:
            stdout, stderr = process.communicate(cnf.text(), timeout=timeout_s)
        except subprocess.TimeoutExpired:
            _kill_process(process)
            process.communicate()
            return {"status": "TIMEOUT", "solver": solver}
        except (OSError, subprocess.SubprocessError):
            _kill_process(process)
            return {"status": "ERROR", "solver": solver}
    finally:
        if registry is not None and registry_lock is not None:
            with registry_lock:
                registry.discard(process)
    output = (stdout or "") + "\n" + (stderr or "")
    if "UNSATISFIABLE" in output or process.returncode == 20:
        return {"status": "UNSAT", "solver": solver}
    if "SATISFIABLE" in output or process.returncode == 10:
        values = {}
        for line in output.splitlines():
            line = line.strip()
            if not line.startswith("v"):
                continue
            for token in line[1:].split():
                try:
                    literal = int(token)
                except ValueError:
                    continue
                if literal:
                    values[abs(literal)] = literal > 0
        return {"status": "SAT", "solver": solver, "model": values}
    return {"status": "ERROR", "solver": solver,
            "detail": output[-200:]}


def race(cnf, timeout_s=10, seeds=(0, 1), solvers=("kissat", "cadical")):
    jobs = [(solver, seed) for solver in solvers for seed in seeds]
    if not jobs or not any(_command(solver, seed) for solver, seed in jobs):
        return {"status": "UNAVAILABLE"}
    registry = set()
    registry_lock = threading.Lock()
    cancel_event = threading.Event()
    executor = ThreadPoolExecutor(max_workers=len(jobs))
    futures = []
    decisive = None
    try:
        futures = [executor.submit(
            _run, cnf, solver, seed, timeout_s, registry, registry_lock,
            cancel_event) for solver, seed in jobs]
        pending = set(futures)
        results = []
        while pending:
            done, pending = wait(pending, timeout=max(0.1, timeout_s + 1),
                                 return_when=FIRST_COMPLETED)
            if not done:
                break
            batch = []
            for future in done:
                try:
                    result = future.result()
                except Exception:
                    result = {"status": "ERROR"}
                results.append(result)
                batch.append(result)
            statuses = {result.get("status") for result in batch}
            finished = statuses & {"SAT", "UNSAT"}
            if finished:
                if len(finished) > 1:
                    decisive = {"status": "UNAVAILABLE"}
                else:
                    decisive = next(result for result in batch
                                    if result.get("status") in finished)
                break
        if decisive is None and not pending:
            decisive = next((result for result in results
                             if result.get("status") in ("SAT", "UNSAT")), None)
    finally:
        cancel_event.set()
        _kill_registered(registry, registry_lock)
        for future in futures:
            future.cancel()
        executor.shutdown(wait=True, cancel_futures=True)
    return decisive or {"status": "UNAVAILABLE"}


def _cex(result, inputs, width):
    model = result.get("model") or {}
    if any(variable not in model or not isinstance(model[variable], bool)
           for bits in inputs for variable in bits):
        return None
    values = []
    for bits in inputs:
        value = 0
        for index, variable in enumerate(bits):
            if model[variable]:
                value |= 1 << index
        values.append(value)
    if len(values) == 1:
        values.append(0)
    return tuple(values)


def equivalence(cand_prog, spec_prog, consts, n_inputs,
                spec_consts=None, width=64, timeout_s=10):
    if os.environ.get("AEGIS_SMT_PORTFOLIO") != "1":
        return "UNAVAILABLE", None
    if not cand_prog or not spec_prog:
        return "UNAVAILABLE", None
    try:
        cnf, inputs = encode_equivalence(
            cand_prog, spec_prog, consts, n_inputs, spec_consts, width)
        result = race(cnf, timeout_s=timeout_s)
    except (PortfolioUnavailable, ValueError, IndexError, TypeError, OSError,
            subprocess.SubprocessError):
        return "UNAVAILABLE", None
    if result["status"] == "UNSAT":
        return "UNSAT", None
    if result["status"] != "SAT":
        return "UNAVAILABLE", None
    cex = _cex(result, inputs, width)
    if cex is None:
        return "UNAVAILABLE", None
    target_consts = consts if spec_consts is None else spec_consts
    try:
        test = tuple(cex[:n_inputs])
        got = prog_on_tests(cand_prog, consts, n_inputs, [test], width)
        expected = prog_on_tests(spec_prog, target_consts, n_inputs, [test], width)
    except Exception:
        return "UNAVAILABLE", None
    if got == expected:
        return "UNAVAILABLE", None
    return "SAT", cex
