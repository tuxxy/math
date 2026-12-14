"""Rebuild the extension modules, audit axiom dependencies and replay the proof exports.

Run from the parent package with lake env python3 extension/verify.py [--wide].
Python 3.9 or later is required for TopologicalSorter.
"""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

WIDE = """
chain chain_form derivative_step affine_support input_iff input_degree ternary_input
input_dvd grid_dvd pay_dvd simulate project_input vars_input active_small
grid_nonempty grid_zero projected_grid replay_factors replay_input script_replay
of_good wide_masks wide_count wide_growing wide_asymptotic wide_no_polynomial_size
planted_allowed unique_wide collision_count price derive hard_target inconsistent
planted clean_count joint_asymptotic has_ternary differences_card interval_within
of_joint bounded_errors fixed_errors
five_sample_law five_rate_le five_price five_of_bounded five_error_example
""".split()

# These declarations concern partial progress at the logarithmic sample gap.
GAP = """
Homogeneous.gap_log_split Homogeneous.log_of_imbalance Homogeneous.log_cost
Homogeneous.rank_spread Homogeneous.shared_bound Homogeneous.other_split
Homogeneous.incident_pair Homogeneous.crowded_bound Homogeneous.resilient
Homogeneous.rectangle Homogeneous.thin_detects Homogeneous.gap_six
Homogeneous.imbalance_of_extra Homogeneous.unmarked Homogeneous.split_twice
Homogeneous.six_equation Homogeneous.two_splits Homogeneous.many_six
Homogeneous.spread_six Homogeneous.bridge_of_blocks Homogeneous.safe_span
Homogeneous.missing_bound Homogeneous.blocks_law Homogeneous.tested_witness
Homogeneous.cross_transfer Homogeneous.third_witness Homogeneous.paired
Homogeneous.test_injective Homogeneous.gap_if_exact Homogeneous.gap_homogeneous
Homogeneous.beyond_pairs Homogeneous.lower_commutations Homogeneous.lift_generator
Homogeneous.comm_zero Homogeneous.top_normalize First.gap_third First.gap_pair_rare
First.padded_rare First.complete_rare First.quint_cancel First.pair_law
First.no_pair_embedding First.pack_five First.read_pair First.pair_replace_count
First.seven_witness First.ordinary_two First.diagonal_five First.seven_rigid
First.endpoints First.twin First.gap_split First.complete_through First.gap_residual
First.residual_of_short First.gap_sparse_rare First.sparse_rare
First.sparse_concentration First.cover_at First.pointed_count First.hubs_hit
First.pair_cover First.star_rare First.star_active First.gap_first_rare
First.first_rare First.reduce_higher First.order_two_barrier First.gap_if_higher_rare
First.active_law First.amplify First.copies_rigid First.quartic_cancel
First.no_embedding First.replace_count First.clean_live gap_if_rank_rare
rank_reduction badRank_of_short defect_iff gap_force force_law Forces.script
force_of_distance tensor_law Fall.many Fall.weight Fall.spread Fall.coupled
short_fall face_replay detect_low thick_survives gap_products multiplication_lower
product_floor script_floor gap_quartic gap_law asymptotic_reduction heavy_rare
rank_count subbox_bound multiplication_cost bill
""".split()


def sources(pattern):
    return {p.stem: hashlib.sha256(p.read_bytes()).digest() for p in ROOT.glob(pattern)}


def run(args, **kwargs):
    return subprocess.run(args, cwd=ROOT, check=True, **kwargs)


def compile_modules(inputs, out):
    """Compile each source only after its local imports have succeeded."""
    graph = TopologicalSorter()
    for name in inputs:
        text = (ROOT / f"{name}.lean").read_text()
        imports = set(re.findall(r"^(?:public )?import (\w+)", text, re.MULTILINE))
        graph.add(name, *(imports & inputs.keys()))
    graph.prepare()

    def compile_one(name):
        run(["lean", "-j2", "-o", out / f"{name}.olean", f"{name}.lean"])
        print(f"Checked {name}", flush=True)

    jobs = {}
    with ThreadPoolExecutor(max_workers=2) as pool:
        while graph.is_active():
            for name in graph.get_ready():
                jobs[pool.submit(compile_one, name)] = name
            finished, _ = wait(jobs, return_when=FIRST_COMPLETED)
            for job in finished:
                job.result()
                graph.done(jobs.pop(job))


def audit_and_replay(module, prefix, names, out):
    targets = [f"{prefix}.{name}" for name in names]
    commands = [f"import {module}"] + [f"#print axioms {name}" for name in targets]
    audit = run(
        ["lean", "--stdin", "-j2"],
        input="\n".join(commands) + "\n",
        text=True,
        stdout=subprocess.PIPE,
    ).stdout
    print(audit, end="")
    for target in targets:
        reports = re.findall(
            rf"^'{re.escape(target)}' (?:does not depend on any axioms|"
            r"depends on axioms:\s*\[([^\]]*)\])",
            audit,
            flags=re.MULTILINE,
        )
        if len(reports) != 1:
            raise SystemExit(f"Missing or ambiguous axiom report for {target}.")
        axioms = {s.strip() for s in reports[0].split(",") if s.strip()}
        extra = axioms - STANDARD_AXIOMS
        if extra:
            raise SystemExit(f"Unexpected axioms for {target}: {sorted(extra)}")
    print(f"Axiom audit passed for {len(targets)} declarations.", flush=True)

    proof = out / "proof.jsonl"
    with proof.open("wb") as stream:
        run(["leanexport", module, "--", *targets], stdout=stream)
    for checker in ["leanchecker-paranoid", "leanchecker"]:
        run([checker, "--from-export", proof])
        print(f"{checker} accepted the {module} export.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wide", action="store_true", help="Only check the bounded-error proof.")
    args = parser.parse_args()
    pattern = "Wide*.lean" if args.wide else "*.lean"
    inputs = sources(pattern)
    if "WideExample" not in inputs or (not args.wide and "LogSplit" not in inputs):
        raise SystemExit("Missing extension sources.")
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="verify-", dir=ROOT / ".lake") as directory:
        out = Path(directory)
        # Prioritize the freshly checked objects over any cached extension modules.
        os.environ["LEAN_PATH"] = str(out) + os.pathsep + os.environ.get("LEAN_PATH", "")
        os.environ["LEAN_NUM_THREADS"] = "2"
        compile_modules(inputs, out)
        print(f"Checked {len(inputs)} modules.", flush=True)
        audit_and_replay("WideExample", "TernaryLWE.Extension.Wide", WIDE, out)
        if not args.wide:
            audit_and_replay("LogSplit", "TernaryLWE.Extension", GAP, out)
        if inputs != sources(pattern):
            raise SystemExit("Sources changed during verification.")


if __name__ == "__main__":
    main()
