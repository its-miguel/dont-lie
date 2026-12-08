#!/opt/homebrew/bin/python3.11
"""
Run live SOTA baselines (CaDiCaL 1.9.5, CryptoMiniSat 5.18.0, Z3 PbEq) on the
20/20 F7 instances (`benchmarks/f7/manifest.csv`) and attach their live timings
to `reports/the_door/rust_layer30_f7_results.json` alongside the verified Rust
Layer 3.0 results.
"""

import csv
import json
import re
import shutil
import subprocess
import threading
import time
from pathlib import Path

from pysat.formula import CNF
from pysat.solvers import Cadical195
import z3

ROOT = Path(__file__).resolve().parent.parent
F7_MANIFEST = ROOT / "benchmarks" / "f7" / "manifest.csv"
RESULTS_JSON = ROOT / "reports" / "the_door" / "rust_layer30_f7_results.json"
TIMEOUT_SEC = 60.0


def run_cadical(cnf_path: Path, timeout: float):
    cnf = CNF(from_file=str(cnf_path))
    with Cadical195(bootstrap_with=cnf.clauses) as s:
        timed_out = [False]

        def interrupt():
            timed_out[0] = True
            s.interrupt()

        timer = threading.Timer(timeout, interrupt)
        timer.start()
        t0 = time.perf_counter()
        sat = s.solve_limited(expect_interrupt=True)
        dt = time.perf_counter() - t0
        timer.cancel()
        if timed_out[0] or sat is None:
            return "TIMEOUT", timeout
        return ("SAT" if sat else "UNSAT"), dt


def run_cryptominisat(cnf_path: Path, timeout: float):
    cms_bin = shutil.which("cryptominisat5") or "/opt/homebrew/bin/cryptominisat5"
    t0 = time.perf_counter()
    try:
        p = subprocess.run(
            [cms_bin, "--verb=0", str(cnf_path)],
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        wall = time.perf_counter() - t0
        if p.returncode == 10:
            return "SAT", wall
        elif p.returncode == 20:
            return "UNSAT", wall
        return "ERROR", wall
    except subprocess.TimeoutExpired:
        return "TIMEOUT", timeout


def run_z3_opb(opb_path: Path, timeout: float):
    s = z3.Solver()
    s.set("timeout", int(timeout * 1000))
    vars_map = {}

    def get_v(idx):
        if idx not in vars_map:
            vars_map[idx] = z3.Bool(f"x{idx}")
        return vars_map[idx]

    with open(opb_path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("*"):
                continue
            lhs, rhs = line.split("=")
            rhs_val = int(rhs.replace(";", "").strip())
            terms = [
                (get_v(int(v)), int(c))
                for c, v in re.findall(r"([+-]?\d+)\s+x(\d+)", lhs)
            ]
            s.add(z3.PbEq(terms, rhs_val))

    t0 = time.perf_counter()
    res = s.check()
    dt = time.perf_counter() - t0
    if res == z3.sat:
        return "SAT", dt
    elif res == z3.unsat:
        return "UNSAT", dt
    return "TIMEOUT", min(dt, timeout)


def main():
    assert RESULTS_JSON.exists(), f"Missing {RESULTS_JSON}; run rust --bench-f7 first"
    data = json.loads(RESULTS_JSON.read_text())
    manifest_rows = list(csv.DictReader(open(F7_MANIFEST)))
    assert len(manifest_rows) == 20

    sota_per_instance = []
    solvers = [
        ("CaDiCaL_1.9.5", "DIMACS_CNF", run_cadical),
        ("CryptoMiniSat_5.18.0", "DIMACS_CNF", run_cryptominisat),
        ("Z3_PB_OPB", "OPB_PbEq", run_z3_opb),
    ]

    for row in manifest_rows:
        inst_id = row["instance_id"]
        tn = int(row["target_n"])
        gt = row["ground_truth"]
        cnf_path = ROOT / row["cnf_path"]
        opb_path = ROOT / row["opb_path"]

        entry = {"instance_id": inst_id, "target_n": tn}
        for sname, fmt, fn in solvers:
            path = cnf_path if fmt == "DIMACS_CNF" else opb_path
            outcome, dt = fn(path, TIMEOUT_SEC)
            assert outcome == gt, f"SOTA mismatch {sname} on {inst_id}: {outcome} != {gt}"
            entry[sname] = {"outcome": outcome, "runtime_sec": round(dt, 6)}
        sota_per_instance.append(entry)

    sota_by_scale = {}
    scales = sorted({int(r["target_n"]) for r in manifest_rows})
    for sc in scales:
        sub = [e for e in sota_per_instance if e["target_n"] == sc]
        sota_by_scale[str(sc)] = {}
        for sname, _, _ in solvers:
            rts = sorted(e[sname]["runtime_sec"] for e in sub)
            sota_by_scale[str(sc)][sname] = {
                "solved": len(sub),
                "total": len(sub),
                "avg_runtime_sec": round(sum(rts) / len(rts), 6),
                "median_runtime_sec": round(0.5 * (rts[1] + rts[2]), 6),
                "max_runtime_sec": round(max(rts), 6),
            }

    sota_overall = {}
    for sname, _, _ in solvers:
        rts = [e[sname]["runtime_sec"] for e in sota_per_instance]
        sota_overall[sname] = {
            "solved": len(rts),
            "total": len(rts),
            "total_runtime_sec": round(sum(rts), 6),
            "mean_runtime_sec": round(sum(rts) / len(rts), 6),
            "max_runtime_sec": round(max(rts), 6),
        }

    data["sota_baselines"] = {
        "z3_version": z3.get_version_string(),
        "per_instance": sota_per_instance,
        "by_scale": sota_by_scale,
        "overall": sota_overall,
    }
    RESULTS_JSON.write_text(json.dumps(data, indent=2) + "\n")
    print(f"Updated {RESULTS_JSON} with live SOTA comparisons:")
    print(json.dumps(sota_overall, indent=2))


if __name__ == "__main__":
    main()
