#!/bin/sh
# Offline, from a newly extracted source archive. Set PATH to the pinned Lean distribution.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p .lake
lean --version | grep -F 'version 4.33.0-rc1'
python3 - <<'PY'
from pathlib import Path
import re
src=sorted(Path('Ockhamist').glob('*.lean'))+[Path('Ockhamist.lean'),Path('Audit.lean')]
rx=re.compile(r'\b(sorry|admit|sorryAx|native_decide|trustCompiler|implemented_by)\b|^\s*(?:(?:public|private|protected|noncomputable)\s+)*(?:axiom|opaque|unsafe|elab|macro|syntax)\b',re.M)
for p in src:
    if m:=rx.search(p.read_text()): raise SystemExit(f'Unexpected token in {p}: {m.group(0)}')
print(f'Source gate: {len(src)} Lean files; no prohibited placeholders/declarations.')
PY
lake build
lake env lean --trust=0 Audit.lean > .lake/verified-axioms.log
python3 - <<'PY'
from pathlib import Path
import re
out=Path('.lake/verified-axioms.log').read_text()
items=re.findall(r"'(Ockhamist[^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out)
requested=sum(l.startswith('#print axioms') for l in Path('Audit.lean').read_text().splitlines())
assert len(items)==requested,(len(items),requested)
allow={'propext','Classical.choice','Quot.sound'}
for n,_,v in items:
    assert not v or set(v.split(', ')) <= allow,(n,v)
for n in ['Native.bundled_complete','Native.full_iff','Native.original_full_completeness','Regression.Comb.distinguishing_formula','Regression.Fork.separate_yes_combined_no']:
    assert "Ockhamist."+n in {r[0] for r in items}, n
print(f'All {len(items)} axiom audits passed.')
PY
lake env leanchecker --fresh -v Ockhamist
printf '%s\n' 'Fresh-environment replay of all declarations, including transitive imports: PASS.'
