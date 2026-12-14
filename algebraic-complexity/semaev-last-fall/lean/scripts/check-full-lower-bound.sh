#!/usr/bin/env bash
set -euo pipefail

usage() {
  cat <<'USAGE'
Usage: check-full-lower-bound.sh [--plan] STACKS_WORKSPACE [--prebuilt AINTLIB_WORKSPACE]

Check the full lower bound against the pinned, clean Stacks checkout. --plan
prints the required targets without building them. --prebuilt is forwarded
to scripts/check-aintlib-stacks.sh.
USAGE
}

if [[ ${1-} == --help ]]; then
  usage
  exit 0
fi
plan=false
if [[ ${1-} == --plan ]]; then
  plan=true
  shift
fi
if [[ $# != 1 && ( $# != 3 || ${2-} != --prebuilt ) ]]; then
  usage >&2
  exit 2
fi

repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
stack=$(cd "$1" && pwd -P)
shift
if [[ $# == 2 ]]; then
  aintlib=$(cd "$2" && pwd -P)
else
  aintlib=
fi
if [[ ! -f "$repo/external/SemaevStacksFullLowerBound.lean" ]]; then
  echo 'The full lower-bound source module is not present.' >&2
  exit 1
fi

revision=c496df0d9beea9deaeabcea8492605f9a0a2313b
if [[ $(git -C "$stack" rev-parse HEAD) != "$revision" ||
      -n $(git -C "$stack" status --porcelain) ]]; then
  echo "Expected a clean Stacks checkout at $revision." >&2
  exit 1
fi

# Let Lake select its ordinary package objects without any developer overlays.
unset LEAN_PATH LEAN_SRC_PATH
cd "$stack"
lake env python3 - "$repo" "$stack" "$plan" "$aintlib" <<'PY'
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

repo, stack = map(Path, sys.argv[1:3])
plan_only = sys.argv[3] == "true"
prebuilt = sys.argv[4]
external = repo / "external"
root = repo.parents[1]
test = root / "cohomological-coefficient-test" / "lean"
companion_dirs = [repo, external, test, test / "external"]
if not all(path.is_dir() for path in companion_dirs):
    sys.exit("Run this checker from a checkout containing both the Semaev and coefficient-test directories.")
entry = external / "SemaevStacksFullLowerBound.lean"
theorem = "SemaevLastFall.paperSemaevLowerBound_failure_le_prime"
arithmetic = external / "SemaevAintlib.lean"
arithmetic_revision = "c3bc9bfafaf32cf281da174a7ec287c1e56acc99"


def output(*args, **kwargs):
    return subprocess.check_output(args, text=True, **kwargs).strip()


manifest = json.loads((stack / "lake-manifest.json").read_text())
for package in manifest["packages"]:
    checkout = stack / manifest["packagesDir"] / package["name"]
    if (output("git", "-C", checkout, "rev-parse", "HEAD") != package["rev"]
            or output("git", "-C", checkout, "status", "--porcelain")):
        sys.exit(f"Expected a clean {package['name']} checkout at {package['rev']}.")

if not output("lean", "--version").startswith("Lean (version 4.35.0,"):
    sys.exit("The Stacks pin requires Lean 4.35.0.")
sysroot = Path(output("lean", "--print-prefix")).resolve()
stock_sources = list(dict.fromkeys(Path(path).resolve()
                                  for path in os.environ["LEAN_SRC_PATH"].split(os.pathsep) if path))
source_env = dict(os.environ, LEAN_SRC_PATH=os.pathsep.join(map(str, [*companion_dirs, *stock_sources])))
clean_env = {k: v for k, v in os.environ.items() if k not in {"LEAN_PATH", "LEAN_SRC_PATH"}}


def companion_source(path):
    return path.parent in companion_dirs and path.name.startswith("Semaev")


ordered = {}
visiting = set()
targets = set()


def visit(source):
    if source in ordered:
        return
    if source in visiting:
        sys.exit(f"Circular companion import at {source}.")
    visiting.add(source)
    if source == arithmetic:
        # The AINTLIB checker builds the Hasse/Weil imports and expects this object.
        dependencies = [repo / "SemaevRectangularSlice.lean"]
    else:
        dependencies = [Path(line).resolve() for line in
                        output("lean", "--src-deps", source, env=source_env).splitlines()]
    for dep in dependencies:
        if companion_source(dep):
            visit(dep)
        elif sysroot not in dep.parents:
            root = max((root for root in stock_sources if root in dep.parents),
                       key=lambda path: len(path.parts), default=None)
            if root is None or not dep.is_file():
                sys.exit(f"Cannot locate pinned dependency {dep}.")
            targets.add("+" + ".".join(dep.relative_to(root).with_suffix("").parts))
    visiting.remove(source)
    ordered[source] = None


visit(entry)
if plan_only:
    print("Lake targets:", *sorted(targets), sep="\n")
    print("Companion sources:", *(path.relative_to(root) for path in ordered), sep="\n")
    sys.exit(0)

if targets:
    subprocess.run(["lake", "--fail-fast", "build", *sorted(targets)], env=clean_env, check=True)

build_dir = repo / ".lake"
build_dir.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(prefix="check-full-lower-bound.", dir=build_dir) as stage:
    artifacts = Path(stage)
    lean_path = [stage, os.environ["LEAN_PATH"]]
    compiler_env = dict(os.environ, LEAN_PATH=os.pathsep.join(lean_path))
    for source in ordered:
        if source == arithmetic:
            command = [repo / "scripts/check-aintlib-stacks.sh", stack, artifacts]
            if prebuilt:
                command.extend(["--prebuilt", prebuilt])
            subprocess.run(command, env=clean_env, check=True)
            cache = Path(prebuilt) if prebuilt else repo / ".lake/aintlib-stacks" / arithmetic_revision
            lean_path.append(str(cache / ".lake/build/lib/lean"))
            compiler_env["LEAN_PATH"] = os.pathsep.join(lean_path)
        else:
            print(f"Checking {source.relative_to(root)}", flush=True)
            subprocess.run(["lean", f"--root={source.parent}", "-DwarningAsError=true",
                            "-o", artifacts / source.with_suffix(".olean").name, source],
                           env=compiler_env, check=True)

    audit = artifacts / "Audit.lean"
    audit.write_text(f"import {entry.stem}\n#print axioms {theorem}\n")
    report = output("lean", f"--root={artifacts}", "-DwarningAsError=true", audit, env=compiler_env)
    print(report)
    matches = re.findall(rf"^'{re.escape(theorem)}' (?:does not depend on any axioms|"
                         r"depends on axioms:\s*\[([^\]]*)\])", report, flags=re.MULTILINE)
    if len(matches) != 1:
        sys.exit(f"Missing or ambiguous axiom audit for {theorem}.")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    unexpected = {item.strip() for item in matches[0].split(",") if item.strip()} - allowed
    if unexpected:
        sys.exit(f"Unexpected axioms: {', '.join(sorted(unexpected))}.")
    print(f"Verified {theorem}.")
