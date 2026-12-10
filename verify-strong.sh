#!/bin/sh
# Run at the repository root with the pinned Lean 4.33.0-rc1 toolchain.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake clean
sh verify.sh
for m in StrongCompactness StrongCompleteness StrongConsequences; do
  lake env lean --trust=0 "Ockhamist/$m.lean"
done
lake env leanchecker -v Ockhamist > .lake/strong-module-replay.log
python3 - <<'PY'
from pathlib import Path
import re
expected = {"Ockhamist"} | {"Ockhamist."+p.stem for p in Path("Ockhamist").glob("*.lean")}
actual = set(re.findall(r"^replaying (Ockhamist(?:\.[A-Za-z0-9_]+)*)$",Path(".lake/strong-module-replay.log").read_text(),re.M))
assert actual==expected, sorted(actual^expected)
names = {s.split()[-1] for s in Path("Audit.lean").read_text().splitlines() if s.startswith("#print axioms")}
core = {"saturated_source_of_full_factors","actual_compactness","local_sound","original_strong_completeness","local_consequence_compactness","consistent_iff_actually_satisfiable","empty_premises","LocalTests.open_future_necessitation_fails","LocalTests.open_irr_fails","LocalTests.different_histories_do_not_combine"}
assert {"Ockhamist.Native."+n for n in core} <= names
print(f"PASS: {len(actual)} project modules replayed; all {len(core)} added proof entries audited.")
PY
