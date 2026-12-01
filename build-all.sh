#!/bin/bash
# Builds the 25 modules one after another, in chain order, with `lake build <module>`, so that
# only one module of this repository is compiled at a time (for computers with about 8 GB of
# memory). Then it runs a plain `lake build`, which must find nothing left to compile, and
# prints the axioms of the main theorems.
#
# usage: ./build-all.sh              all 25 modules, then the two checks
#        ./build-all.sh <module>...  only the modules named, in the order given
#
# Run `lake exe cache get` first. Output: build-logs/<module>.out and build-logs/build-all.log.
# Each result line must have exit=0 and end with errors=0 sorry_lines=0: no line of the output
# of the call reports an error, and no line contains the word sorry.
set -u
cd "$(dirname "$0")" || exit 1
export PATH="$HOME/.elan/bin:$PATH"
ALL="SkeletonChain.Interface SkeletonChain.ContactMinimal SkeletonChain.StrictStress
SkeletonChain.SkeletonRelease SkeletonChain.SkeletonEHyp SkeletonChain.SkeletonSecondOrderA
SkeletonChain.SkeletonSecondOrderB SkeletonChain.SkeletonGlue SkeletonChain.PointwiseStress
SkeletonChain.SkeletonMain Reduction.DensityBound Reduction.RobustInterface Reduction.Core01
Reduction.Core02 Reduction.Core03 Reduction.Core04 Reduction.Core05 Reduction.Solution
Reduction.RobustMain Reduction.Main OMAReductions.R_Erdos99_erdos_99_R3 Reduction.StepH2
Reduction.StepH3 Reduction.StepH4 Reduction.SiteCheck"
L=build-logs
mkdir -p "$L"
# With python3: wall time, CPU time and peak memory of the call. Without it: the plain call.
timed() {
  if command -v python3 >/dev/null 2>&1; then python3 scripts/timed.py "$@"; else shift; "$@"; fi
}
if [ $# -gt 0 ]; then MODULES="$*"; else MODULES="$ALL"; fi
for m in $MODULES; do
  echo "$(date -u +%H:%M:%S) start $m" >> "$L/build-all.log"
  timed "$m" lake build "$m" > "$L/$m.out" 2>&1
  rc=$?
  t=$(grep '^TIMED' "$L/$m.out" | tail -n 1)
  ne=$(grep -v '\.lake/packages' "$L/$m.out" | grep -cE '(^|: )error')
  ns=$(grep -v '\.lake/packages' "$L/$m.out" | grep -ci 'sorry')
  echo "$(date -u +%H:%M:%S) $m exit=$rc $t errors=$ne sorry_lines=$ns" | tee -a "$L/build-all.log"
  if [ "$rc" -ne 0 ]; then echo "STOP at $m, see $L/$m.out" | tee -a "$L/build-all.log"; exit 1; fi
done
if [ $# -gt 0 ]; then exit 0; fi
echo "$(date -u +%H:%M:%S) all 25 modules built" | tee -a "$L/build-all.log"
timed "plain-lake-build" lake build > "$L/lake-build.out" 2>&1
rc=$?
n=$(grep -cE 'Built (SkeletonChain|Reduction|OMAReductions)\.' "$L/lake-build.out")
echo "$(date -u +%H:%M:%S) plain lake build: exit=$rc modules_compiled_in_this_call=$n $(grep '^TIMED' "$L/lake-build.out" | tail -n 1)" | tee -a "$L/build-all.log"
if [ "$rc" -ne 0 ]; then exit 1; fi
lake env lean scripts/PrintAxioms.lean 2>&1 | tee "$L/axioms.out"
