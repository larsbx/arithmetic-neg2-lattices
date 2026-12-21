#!/usr/bin/env bash
# Positive: library builds and axiom audit is clean. Negative: every mutant must fail.
set -u; cd "$(dirname "$0")/.."; export PATH=${LEAN_BIN:-/tmp/lean-4.36.0-linux/bin}:$PATH
lake build >/dev/null 2>&1 || { echo "FAIL build"; exit 1; }
bad=$(lake env lean test/Axioms.lean 2>&1 | grep -v "\[propext, Classical.choice, Quot.sound\]" | grep -c "axioms")
[ "$bad" -eq 0 ] && echo "ok   axioms: only propext/choice/Quot.sound" || { echo "FAIL axioms"; exit 1; }
! grep -rq "sorry" SpecZNeg2/ && echo "ok   no sorry" || { echo "FAIL sorry"; exit 1; }
for f in test/mutants/*.lean; do
  if lake env lean "$f" >/dev/null 2>&1; then echo "FAIL mutant accepted: $f"; exit 1; else echo "ok   mutant rejected: $(basename "$f")"; fi
done
