#!/bin/sh
# Property-based fuzzing of the codecs: each run prints "fails=0" when the property holds.
# Usage: tools/fuzz/run.sh [seed...]   (default seeds 1 2 3); a failure prints its inputs, replay with its seed.
set -e
cd "$(dirname "$0")/../.."
lake build >/dev/null
status=0
for seed in ${@:-1 2 3}; do
  for f in Symbols Units Pairs Floats; do
    out=$(lake env lean --run "tools/fuzz/$f.lean" "$seed" 2>&1 | grep -v '^\s*\[apply\]\|Hint\|^$' | tail -12)
    echo "$f seed $seed: $(echo "$out" | tail -1)"
    case "$out" in *"fails=0"*) ;; *) echo "$out"; status=1 ;; esac
  done
done
exit $status
