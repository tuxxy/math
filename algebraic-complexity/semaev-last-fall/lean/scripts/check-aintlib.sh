#!/usr/bin/env bash
set -euo pipefail

repo=$(cd "$(dirname "$0")/.." && pwd -P)
revision=c3bc9bfafaf32cf281da174a7ec287c1e56acc99
upstream_mathlib=805bbc496804387c2c87f9773b149ddd3a5286d2
project_mathlib=31ce06eaadf4a200c0e1407c5f10953cf606b8f8

usage() {
  cat <<'USAGE'
Usage: scripts/check-aintlib.sh [--prebuilt AINTLIB_WORKSPACE]

Build the pinned AINTLIB Hasse and torsion targets against the project's Lean
and Mathlib pins, then check the two Lean bridges and their axioms. An existing
compatible AINTLIB workspace can be supplied with --prebuilt. For an offline
source build, set AINTLIB_ARCHIVE to the GitHub tarball for the pinned commit.
USAGE
}

if [[ $# == 1 && $1 == --help ]]; then
  usage
  exit 0
fi
if [[ $# != 0 && ( $# != 2 || $1 != --prebuilt ) ]]; then
  usage >&2
  exit 2
fi

if [[ $# == 2 ]]; then
  aintlib=$(cd "$2" && pwd -P)
fi
archive_override=${AINTLIB_ARCHIVE:-}
if [[ -n "$archive_override" && "$archive_override" != /* ]]; then
  archive_override="$(pwd -P)/$archive_override"
fi
cd "$repo"
lake build SemaevRectangularSlice

if [[ $# == 0 ]]; then
  cache="$repo/.lake/aintlib"
  aintlib="$cache/$revision-$project_mathlib"
  mkdir -p "$cache"
  if [[ ! -d "$aintlib" ]]; then
    stage=$(mktemp -d "$cache/stage.XXXXXXXX")
    trap 'rm -rf "$stage"' EXIT
    archive=${archive_override:-"$stage/aintlib.tar.gz"}
    if [[ -z "$archive_override" ]]; then
      curl --fail --silent --show-error --location --retry 3 \
        "https://codeload.github.com/CBirkbeck/AINTLIB/tar.gz/$revision" -o "$archive"
    fi
    tar -tzf "$archive" "AINTLIB-$revision/lakefile.toml" > /dev/null
    mkdir "$stage/source"
    tar -xzf "$archive" --strip-components 1 -C "$stage/source"

    # Make the two compatibility edits for the project's Mathlib revision.
    patch -s -d "$stage/source" -p1 <<'PATCH'
--- a/projects/HasseWeil/HasseWeil/Foundation/Ramification.lean
+++ b/projects/HasseWeil/HasseWeil/Foundation/Ramification.lean
@@ -588,8 +588,8 @@
     (h_cubic_factor : X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆ - C δ = (X - C x₀) * w₃)
     (hα : α ^ 2 = δ) :
     (AdjoinRoot.mk E.polynomial (Y - C (C α))) ^ 2 ∈ P := by
-  haveI hCharP_FX : CharP F[X] 2 := Polynomial.charP
-  haveI hCharP_FXY : CharP F[X][Y] 2 := Polynomial.charP
+  haveI hCharP_FX : CharP F[X] 2 := inferInstance
+  haveI hCharP_FXY : CharP F[X][Y] 2 := inferInstance
   have h_two_FX : (2 : F[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero F[X] 2
   have h_two_FXY : (2 : F[X][Y]) = 0 := by exact_mod_cast CharP.cast_eq_zero F[X][Y] 2
   have h_step : (AdjoinRoot.mk E.polynomial (Y - C (C α))) ^ 2 =
--- a/projects/HasseWeil/HasseWeil/Foundation/Curves/Valuation/Infinity.lean
+++ b/projects/HasseWeil/HasseWeil/Foundation/Curves/Valuation/Infinity.lean
@@ -760,14 +760,12 @@
         rw [add_zero, map_zero, ordAtInfty_zero]
         exact min_le_left _ _
-      · have hofR_ne_p : (RatFunc.ofFractionRing p : RatFunc F) ≠ 0 := ofFractionRing_ne_zero hp
-        have hofR_ne_q : (RatFunc.ofFractionRing q : RatFunc F) ≠ 0 := ofFractionRing_ne_zero hq
-        have hofR_ne_pq : (RatFunc.ofFractionRing (p + q) : RatFunc F) ≠ 0 :=
+      · have hofR_ne_pq : (RatFunc.ofFractionRing (p + q) : RatFunc F) ≠ 0 :=
           ofFractionRing_ne_zero hpq
         rw [C.ordAtInfty_algebraMap_fracPolyX_of_ne_zero hp,
           C.ordAtInfty_algebraMap_fracPolyX_of_ne_zero hq,
           C.ordAtInfty_algebraMap_fracPolyX_of_ne_zero hpq]
         have h_add_le := RatFunc.intDegree_add_le (x := (RatFunc.ofFractionRing p : RatFunc F))
-          (y := (RatFunc.ofFractionRing q : RatFunc F)) hofR_ne_q (by
+          (y := (RatFunc.ofFractionRing q : RatFunc F)) (by
             rw [← RatFunc.ofFractionRing_add]
             exact hofR_ne_pq)
         rw [← RatFunc.ofFractionRing_add] at h_add_le
PATCH

    # Align the cached workspace and reuse exactly this project's dependencies.
    cp lean-toolchain "$stage/source/lean-toolchain"
    python3 - "$stage/source" "$upstream_mathlib" "$project_mathlib" <<'PY'
import json
import sys
from pathlib import Path

source = Path(sys.argv[1])
old_rev, expected_rev = sys.argv[2:]
manifest = json.loads(Path("lake-manifest.json").read_text())
mathlib = next(pkg for pkg in manifest["packages"] if pkg["name"] == "mathlib")
if mathlib["rev"] != expected_rev:
    sys.exit(f"The AINTLIB compatibility patch expects Mathlib {expected_rev}.")

config_file = source / "lakefile.toml"
config = config_file.read_text()
old_url = "https://github.com/leanprover-community/mathlib4.git"
if config.count(old_rev) != 1 or config.count(old_url) != 1:
    sys.exit("Unexpected Mathlib declaration in the pinned AINTLIB source.")
config_file.write_text(config.replace(old_rev, expected_rev).replace(old_url, mathlib["url"]))
manifest["name"] = "AINTLIB"
(source / "lake-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
PY
    mkdir -p "$stage/source/.lake"
    ln -s "$repo/.lake/packages" "$stage/source/.lake/packages"
    mv "$stage/source" "$aintlib"
  fi
fi

cmp "$repo/lean-toolchain" "$aintlib/lean-toolchain"
python3 - "$aintlib/lake-manifest.json" "$project_mathlib" <<'PY'
import json
import sys
from pathlib import Path

project = json.loads(Path("lake-manifest.json").read_text())
aintlib = json.loads(Path(sys.argv[1]).read_text())
project_mathlib = next(pkg for pkg in project["packages"] if pkg["name"] == "mathlib")
if project_mathlib["rev"] != sys.argv[2] or project["packages"] != aintlib["packages"]:
    sys.exit("AINTLIB must use the project's exact locked dependencies.")
PY

if [[ $# == 0 ]]; then
  (cd "$aintlib" && lake --log-level=error build \
    HasseWeil.HasseBound HasseWeil.HasseBound.WeilPairing.TorsionCardEll)
fi

# shellcheck disable=SC2016
if ! audit=$(lake env bash -c 'export LEAN_PATH="$LEAN_PATH:$1"; exec lean -DwarningAsError=true "$2"' \
  bash "$aintlib/.lake/build/lib/lean" external/SemaevAintlib.lean 2>&1); then
  printf '%s\n' "$audit" >&2
  exit 1
fi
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
