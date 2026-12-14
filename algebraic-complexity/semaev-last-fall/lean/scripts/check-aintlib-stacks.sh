#!/usr/bin/env bash
set -euo pipefail

repo=$(cd "$(dirname "$0")/.." && pwd -P)
stack_revision=c496df0d9beea9deaeabcea8492605f9a0a2313b
revision=c3bc9bfafaf32cf281da174a7ec287c1e56acc99
mathlib_revision=56a005855ea17e0b0958f73ec801ae140b0a1679

usage() {
  cat <<'USAGE'
Usage: scripts/check-aintlib-stacks.sh STACKS_WORKSPACE COMPANION_OLEANS [--prebuilt AINTLIB_WORKSPACE]

Check the AINTLIB arithmetic bridge on the exact Lean/Mathlib pin used by
the Stacks geometry modules. COMPANION_OLEANS must contain the project
modules built under the Stacks environment, including SemaevRectangularSlice.
Set AINTLIB_ARCHIVE to a local tarball of the pinned AINTLIB commit for an
offline source build.
USAGE
}

if [[ ${1-} == --help ]]; then
  usage
  exit 0
fi
if [[ $# != 2 && ( $# != 4 || ${3-} != --prebuilt ) ]]; then
  usage >&2
  exit 2
fi
stack=$(cd "$1" && pwd -P)
oleans=$(cd "$2" && pwd -P)
if [[ $(git -C "$stack" rev-parse HEAD) != "$stack_revision" ]]; then
  echo "Expected Stacks commit $stack_revision." >&2
  exit 1
fi
if [[ ! -f "$oleans/SemaevRectangularSlice.olean" ]]; then
  echo "Compile SemaevRectangularSlice under the Stacks pin first." >&2
  exit 1
fi

if [[ $# == 4 ]]; then
  aintlib=$(cd "$4" && pwd -P)
else
  cache="$repo/.lake/aintlib-stacks"
  aintlib="$cache/$revision"
  if [[ ! -d "$aintlib" ]]; then
    mkdir -p "$cache"
    stage=$(mktemp -d "$cache/stage.XXXXXXXX")
    trap 'rm -rf "$stage"' EXIT
    archive=${AINTLIB_ARCHIVE:-"$stage/aintlib.tar.gz"}
    if [[ -z ${AINTLIB_ARCHIVE:-} ]]; then
      curl --fail --silent --show-error --location --retry 3 \
        "https://codeload.github.com/CBirkbeck/AINTLIB/tar.gz/$revision" -o "$archive"
    fi
    tar -tzf "$archive" "AINTLIB-$revision/lakefile.toml" > /dev/null
    mkdir "$stage/source"
    tar -xzf "$archive" --strip-components 1 -C "$stage/source"
    patch -s -d "$stage/source" -p1 < "$repo/scripts/aintlib-stacks-compat.patch"
    cp "$stack/lean-toolchain" "$stage/source/lean-toolchain"
    python3 - "$stack/lake-manifest.json" "$stage/source/lake-manifest.json" "$mathlib_revision" <<'PY'
import json
import sys
from pathlib import Path

manifest = json.loads(Path(sys.argv[1]).read_text())
mathlib = next(package for package in manifest["packages"] if package["name"] == "mathlib")
if mathlib["rev"] != sys.argv[3]:
    sys.exit(f"The AINTLIB patch expects Mathlib {sys.argv[3]}.")
mathlib["inputRev"] = mathlib["rev"]
manifest["name"] = "AINTLIB"
Path(sys.argv[2]).write_text(json.dumps(manifest, indent=2) + "\n")
PY
    cat > "$stage/source/lakefile.toml" <<CONFIG
name = "AINTLIB"
requiresModuleSystem = true

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "$mathlib_revision"

[[lean_lib]]
name = "Common"
srcDir = "Common"
[lean_lib.leanOptions]
autoImplicit = false
relaxedAutoImplicit = false

[[lean_lib]]
name = "HasseWeil"
srcDir = "projects/HasseWeil"
[lean_lib.leanOptions]
relaxedAutoImplicit = false
maxSynthPendingDepth = 3
CONFIG
    mkdir -p "$stage/source/.lake"
    ln -s "$stack/.lake/packages" "$stage/source/.lake/packages"
    mv "$stage/source" "$aintlib"
  fi
fi

cmp "$stack/lean-toolchain" "$aintlib/lean-toolchain"
python3 - "$stack/lake-manifest.json" "$aintlib/lake-manifest.json" "$mathlib_revision" <<'PY'
import json
import sys
from pathlib import Path

def pins(file):
    package_keys = ("name", "url", "rev", "subDir")
    return {tuple(package.get(key) for key in package_keys)
            for package in json.loads(Path(file).read_text())["packages"]}

stack = pins(sys.argv[1])
if not any(name == "mathlib" and rev == sys.argv[3] for name, _, rev, _ in stack):
    sys.exit(f"The AINTLIB patch expects Mathlib {sys.argv[3]}.")
if stack != pins(sys.argv[2]):
    sys.exit("AINTLIB must use the exact Stacks package pins.")
PY

if [[ $# == 2 ]]; then
  (cd "$aintlib" && lake --log-level=error build \
    HasseWeil.HasseBound HasseWeil.HasseBound.WeilPairing.TorsionCardEll)
fi

audit=$(
  cd "$stack"
  lake env bash -c '
    export LEAN_PATH="$1:$2:$LEAN_PATH"
    exec lean --root="$3/external" -DwarningAsError=true -o "$1/SemaevAintlib.olean" \
      "$3/external/SemaevAintlib.lean"
  ' bash "$oleans" "$aintlib/.lake/build/lib/lean" "$repo" 2>&1
) || { printf '%s\n' "$audit" >&2; exit 1; }
printf '%s\n' "$audit"
python3 - "$audit" <<'PY'
import re
import sys

expected = {
    "aintHasseBase",
    "recursiveSemaevProjectionTailAint",
    "aintIntegerMultiplicationKernel_card",
    "aintIntegerMultiplicationFibre",
    "aintBoundedIntegerMultiplicationFibre",
    "paperSemaevLowerBound_failure_le_prime_of_rectangularInjectivity",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
matches = re.findall(r"'SemaevLastFall\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", sys.argv[1])
if {name for name, _ in matches} != expected:
    sys.exit("The audit did not report all expected bridge declarations.")
for name, axioms in matches:
    unexpected = {item.strip() for item in axioms.split(",") if item.strip()} - allowed
    if unexpected:
        sys.exit(f"{name} uses unexpected axioms: {', '.join(sorted(unexpected))}")
PY
