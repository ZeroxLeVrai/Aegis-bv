"""V25 — aegis-playground : démo web interactive temps réel, 100 % stdlib.

Serveur http.server (uniquement sur 127.0.0.1) + interface sombre embarquée
(zéro dépendance externe) : presets en 1 clic (Souper InstCombine, Minotaur
vpternlog, division magique Granlund-Montgomery, expression composée),
largeur 8..512 bits, profil eco/balanced/max/extreme, --lean-db opt-in, et
affichage côte à côte du code optimisé (C99 / Rust) et du certificat Lean 4.

API JSON : POST /api/optimize {spec, consts, n_inputs, width, profile,
lean_db} → statut, coût, gain, code émis et certificat. Aucun statut n'est
inventé : le playground reflète exactement le pipeline (PROVED / CACHED /
CANDIDATE / FAILED) — fail-closed identique au CLI.
"""

import argparse
import json
import os
import sys
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                "aegis_bv"))

from _version import __version__

_MAX_BODY = 65536
_OPTIMIZE_LOCK = threading.Semaphore(1)

PRESETS = [
    {"id": "souper", "label": "Souper InstCombine — x * 315",
     "spec": "mul:0,3", "consts": "315", "n_inputs": 1, "width": 64},
    {"id": "minotaur", "label": "Minotaur — (x ^ y) ^ y ≡ x",
     "spec": "xor:0,1;xor:4,1", "consts": "", "n_inputs": 2, "width": 64},
    {"id": "granlund", "label": "Granlund-Montgomery — x / 3",
     "spec": "udiv:0,3", "consts": "3", "n_inputs": 1, "width": 64},
    {"id": "compose", "label": "Composée — (x * 45) + (y * 73)",
     "spec": "mul:0,4;mul:1,5;add:6,7", "consts": "45,73",
     "n_inputs": 2, "width": 64},
]

_PAGE = r"""<!doctype html>
<html lang="fr"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Aegis-bv __VERSION__ — Verified Superoptimizer</title>
<style>
:root{--bg:#0b0e14;--panel:#121722;--edge:#1e2636;--txt:#dbe4f0;
--dim:#7d8aa0;--acc:#7c6cff;--ok:#3fd68f;--warn:#f0b429;--bad:#f05e5e;
--mono:'SF Mono',Consolas,'Liberation Mono',monospace}
*{box-sizing:border-box;margin:0}
body{background:var(--bg);color:var(--txt);
font:15px/1.5 -apple-system,'Segoe UI',Roboto,sans-serif;padding:24px}
h1{font-size:22px}h1 .v{color:var(--acc)}
.sub{color:var(--dim);margin:4px 0 20px;font-size:13px}
.card{background:var(--panel);border:1px solid var(--edge);
border-radius:12px;padding:16px;margin-bottom:16px}
label{display:block;font-size:12px;color:var(--dim);
text-transform:uppercase;letter-spacing:.08em;margin:10px 0 4px}
textarea,select,input[type=text]{width:100%;background:#0d1119;color:var(--txt);
border:1px solid var(--edge);border-radius:8px;padding:9px 11px;
font-family:var(--mono);font-size:13px}
textarea{min-height:64px;resize:vertical}
.row{display:flex;gap:12px;flex-wrap:wrap}
.row>div{flex:1;min-width:140px}
button.go{background:var(--acc);color:#fff;border:0;border-radius:8px;
padding:11px 22px;font-size:15px;font-weight:600;cursor:pointer;margin-top:14px}
button.go:hover{filter:brightness(1.15)}
.preset{display:inline-block;background:#171d2b;border:1px solid var(--edge);
color:var(--txt);border-radius:999px;padding:6px 14px;margin:3px 6px 3px 0;
font-size:13px;cursor:pointer}
.preset:hover{border-color:var(--acc)}
.chk{display:flex;align-items:center;gap:8px;margin-top:10px;font-size:14px}
.grid{display:grid;grid-template-columns:1fr 1fr;gap:16px}
@media(max-width:900px){.grid{grid-template-columns:1fr}}
pre{background:#0d1119;border:1px solid var(--edge);border-radius:8px;
padding:12px;font-family:var(--mono);font-size:12.5px;overflow-x:auto;
white-space:pre-wrap;min-height:60px}
.badge{display:inline-block;border-radius:6px;padding:2px 10px;
font-size:12px;font-weight:700;font-family:var(--mono)}
.b-PROVED{background:#123d2b;color:var(--ok)}
.b-CACHED{background:#123d2b;color:var(--ok)}
.b-CANDIDATE{background:#3d3312;color:var(--warn)}
.b-FAILED{background:#3d1616;color:var(--bad)}
h3{font-size:13px;color:var(--dim);text-transform:uppercase;
letter-spacing:.08em;margin-bottom:8px}
.meta{font-family:var(--mono);font-size:13px;color:var(--dim)}
</style></head><body>
<h1>▚ Aegis-bv <span class="v">__VERSION__</span> — Verified Superoptimizer</h1>
<div class="sub">Chaque optimisation est prouvée par Lean 4 <code>bv_decide</code>
+ <code>#print axioms</code> et re-vérifiée par Bitwuzla — fail-closed :
aucun statut sans preuve complète.</div>

<div class="card">
  <label>Presets (1 clic)</label>
  <div id="presets"></div>
  <div class="row">
    <div><label>Spec IR (op:r1,r2;…)</label>
      <textarea id="spec">mul:0,3</textarea></div>
    <div><label>Constantes (séparées par des virgules)</label>
      <input type="text" id="consts" value="315"></div>
  </div>
  <div class="row">
    <div><label>Arité (entrées)</label>
      <select id="n_inputs"><option>1</option><option>2</option></select></div>
    <div><label>Largeur (bits)</label>
      <select id="width">
        <option>8</option><option>16</option><option>32</option>
        <option selected>64</option><option>128</option>
        <option>256</option><option>512</option>
      </select></div>
    <div><label>Profil</label>
      <select id="profile">
        <option value="eco">eco</option>
        <option value="balanced" selected>balanced</option>
        <option value="max">max</option>
        <option value="extreme">extreme</option>
      </select></div>
  </div>
  <div class="chk"><input type="checkbox" id="lean_db">
    <span>--lean-db (mine d'or Lean 4, désactivée par défaut)</span></div>
  <button class="go" onclick="go()">▶ Optimiser &amp; prouver</button>
  <span class="meta" id="timing"></span>
</div>

<div class="card">
  <span class="badge" id="status">—</span>
  <span class="meta" id="costs"></span>
</div>

<div class="grid">
  <div class="card"><h3>C99 optimisé</h3><pre id="c99">// —</pre></div>
  <div class="card"><h3>Rust optimisé</h3><pre id="rust">// —</pre></div>
  <div class="card"><h3>Spec → Lean 4</h3><pre id="lean_t">--</pre></div>
  <div class="card"><h3>Candidat → Lean 4 (certificat bv_decide)</h3>
    <pre id="lean_c">--</pre></div>
</div>

<script>
const PRESETS = __PRESETS__;
const box = document.getElementById('presets');
PRESETS.forEach(p => {
  const b = document.createElement('button');
  b.className = 'preset'; b.textContent = p.label;
  b.onclick = () => {
    document.getElementById('spec').value = p.spec;
    document.getElementById('consts').value = p.consts;
    document.getElementById('n_inputs').value = p.n_inputs;
    document.getElementById('width').value = p.width;
  };
  box.appendChild(b);
});
async function go() {
  const body = {
    spec: document.getElementById('spec').value,
    consts: document.getElementById('consts').value,
    n_inputs: parseInt(document.getElementById('n_inputs').value),
    width: parseInt(document.getElementById('width').value),
    profile: document.getElementById('profile').value,
    lean_db: document.getElementById('lean_db').checked
  };
  document.getElementById('timing').textContent = ' ⏳ optimisation…';
  const t0 = performance.now();
  const r = await fetch('/api/optimize', {method: 'POST',
    headers: {'Content-Type': 'application/json'},
    body: JSON.stringify(body)});
  const d = await r.json();
  const dt = ((performance.now() - t0) / 1000).toFixed(1);
  document.getElementById('timing').textContent = ` (${dt}s)`;
  const st = document.getElementById('status');
  st.textContent = d.status || 'ERROR'; st.className = 'badge b-' + d.status;
  document.getElementById('costs').textContent = d.error ?
    (' ⚠ ' + d.error) :
    ` coût ${d.spec_cost} → ${d.cost} (−${d.gain_pct}%) · étage ${d.stage} · Lean ${d.lean_s}s`;
  document.getElementById('c99').textContent = d.c99 || '// émission refusée (statut non PROVED, fail-closed)';
  document.getElementById('rust').textContent = d.rust || '// émission refusée (statut non PROVED, fail-closed)';
  document.getElementById('lean_t').textContent = d.lean_target || '--';
  document.getElementById('lean_c').textContent = d.lean_cand || '--';
}
</script></body></html>
"""


def _optimize(payload):
    from ir import parse_spec_ir, prog_cost, prog_to_lean
    from pipeline import optimize
    from resources import resolve_resource_plan

    spec = str(payload.get("spec", "")).strip()
    consts = []
    for tok in str(payload.get("consts", "")).split(","):
        tok = tok.strip()
        if tok:
            consts.append(int(tok, 0))
    n_inputs = int(payload.get("n_inputs", 1))
    width = int(payload.get("width", 64))
    profile = str(payload.get("profile", "balanced"))
    lean_db = bool(payload.get("lean_db", False))

    spec_prog = parse_spec_ir(spec)
    mask = (1 << width) - 1
    consts = [c & mask for c in consts]
    if 0 not in consts:
        consts = [0] + consts
    if 1 not in consts:
        consts = [consts[0], 1] + consts[1:]
    plan = resolve_resource_plan(profile=profile)
    res = optimize(spec_prog, consts, n_inputs, name="playground",
                   max_cost=max(6, prog_cost(spec_prog)),
                   node_budget=plan["node_budget"],
                   smt_time_budget=min(plan["smt_budget"], 30), use_cache=False,
                   verbose=False, width=width, fast=True,
                   engine_timeout=15, use_lean_db=lean_db)
    out = {"status": res["status"], "spec_cost": None, "cost": None,
           "gain_pct": 0, "stage": res.get("stage"),
           "lean_s": res.get("lean_s"), "c99": None, "rust": None,
           "lean_target": None, "lean_cand": None}
    sc = prog_cost(spec_prog)
    out["spec_cost"] = sc
    out["cost"] = res.get("cost")
    if sc and res.get("cost") is not None:
        out["gain_pct"] = round(100 * (1 - res["cost"] / sc), 1)
    out["lean_target"] = prog_to_lean(spec_prog, consts, n_inputs, None,
                                      width)
    if res.get("prog") is not None:
        out["lean_cand"] = prog_to_lean(res["prog"], res["consts"],
                                        n_inputs, None, width)
    if res["status"] in ("PROVED", "CACHED"):
        try:
            from emitcode import emit_c, emit_rust
            res2 = {"status": "PROVED", "prog": res["prog"],
                    "consts": res["consts"], "hypotheses": []}
            out["c99"] = emit_c(res2, n_inputs, name="aegis_opt",
                                width=width)
            out["rust"] = emit_rust(res2, n_inputs, name="aegis_opt",
                                    width=width)
        except Exception as e:
            out["c99"] = out["rust"] = f"// émission refusée : {e}"
    return out


class Handler(BaseHTTPRequestHandler):
    def _send(self, code, body, ctype):
        data = body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        page = (_PAGE.replace("__PRESETS__", json.dumps(PRESETS))
                     .replace("__VERSION__", __version__))
        self._send(200, page, "text/html; charset=utf-8")

    def do_POST(self):
        if self.path.rstrip("/") != "/api/optimize":
            self._send(404, '{"error": "endpoint inconnu"}',
                       "application/json")
            return
        try:
            length = int(self.headers.get("Content-Length", 0))
            if length > _MAX_BODY:
                self._send(413, '{"error": "corps trop volumineux"}',
                           "application/json")
                return
            payload = json.loads(self.rfile.read(length) or b"{}")
        except (ValueError, json.JSONDecodeError):
            self._send(400, '{"error": "JSON invalide"}',
                       "application/json")
            return
        if not _OPTIMIZE_LOCK.acquire(blocking=False):
            self._send(429, '{"error": "optimisation déjà en cours"}',
                       "application/json")
            return
        try:
            out = _optimize(payload)
            self._send(200, json.dumps(out, ensure_ascii=False),
                       "application/json")
        except Exception as e:
            self._send(200, json.dumps(
                {"status": "ERROR", "error": f"{type(e).__name__}: {e}"},
                ensure_ascii=False), "application/json")
        finally:
            _OPTIMIZE_LOCK.release()

    def log_message(self, fmt, *args):
        pass


def main(argv=None):
    ap = argparse.ArgumentParser(
        prog="aegis-playground",
        description=f"Aegis-bv {__version__} : playground web temps réel "
                    "(localhost uniquement)")
    ap.add_argument("--port", type=int, default=8000)
    args = ap.parse_args(argv)
    srv = ThreadingHTTPServer(("127.0.0.1", args.port), Handler)
    print(f"▶ Aegis-bv playground : http://127.0.0.1:{args.port} "
          "(Ctrl-C pour arrêter)")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    return 0


if __name__ == "__main__":
    sys.exit(main())
