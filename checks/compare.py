"""Reproduce the two statement checks without compiling the conjecture stub.

If given a source directory for formal-conjectures, read the files from
that checkout. Otherwise use the two included snapshots, never imported by Lean.
"""
from pathlib import Path
import hashlib
import re
import sys

BASE = Path(__file__).resolve().parent
REV = 'e67fd72ee1f47cc0f1056536be90f642ba124d55'
FILES = ('FormalConjectures/ErdosProblems/1176.lean',
         'FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean')
def get(p):
    copy = BASE / 'upstream' / (Path(p).name + '.txt')
    data = (Path(sys.argv[1]) / p if len(sys.argv)>1 else copy).read_bytes()
    if data != copy.read_bytes():
        raise SystemExit('Different upstream file ' + p)
    print(hashlib.sha256(data).hexdigest(), p)
    return data.decode()
def extract(s, a, b):
    return s.split(a, 1)[1].split(b, 1)[0].strip()
def compare(x, y, label):
    if not x or x.split() != y.split():
        raise SystemExit('Mismatch in ' + label + '\n' + x + '\n' + y)
    print('MATCH', label, 'modulo whitespace')
print('formal-conjectures', REV)
problem, vertex = map(get,FILES)
local = (BASE.parent/'lean/Erdos1176/Statement.lean').read_text()
compare(extract(problem, 'theorem erdos_1176 :', ' := by'),
        extract(local, 'def erdos_1176 : Prop :=', '\n\n'), 'erdos_1176, proposition')
prefix = 'noncomputable def chromaticCardinal'
compare(extract(vertex, prefix, '\n\n'), extract(local, prefix, '\n\n'), 'chromaticCardinal, signature and body')
