"""Reproduce the two statement checks without compiling the conjecture stub.

If given a source directory for formal-conjectures, read the files from
that checkout. Otherwise use the two included snapshots, never imported by Lean.
"""
from pathlib import Path
import hashlib
import sys

BASE = Path(__file__).resolve().parent
REV = 'e67fd72ee1f47cc0f1056536be90f642ba124d55'
FILES = ('FormalConjectures/ErdosProblems/1176.lean',
         'FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean')
# Pin all bytes, including names, imports and notation outside the excerpts.
# A changed file needs a fresh review even if only a comment changed.
STATEMENT = 'f96ffabb0ba25d2ed4c2bed98bc13e1629072ddbfe489ccba739700c864fadb8'
UPSTREAM = {
    FILES[0]: '8558af209c9eae812ca62df6f21d1889cb0d3cd36f03705696823f6af4d91d2e',
    FILES[1]: '8359fad57eb96580a08bb35bf4fe83526b5d49bda8db727a067be5ee18055e28',
}

def verified(path, expected):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise SystemExit('Unexpected SHA-256 for ' + path.name + ' (full file)')
    return data

def get(p):
    copy = BASE / 'upstream' / (Path(p).name + '.txt')
    data = verified(copy, UPSTREAM[p])
    if len(sys.argv)>1 and data != (Path(sys.argv[1]) / p).read_bytes():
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
local = verified(BASE.parent/'lean/Erdos1176/Statement.lean', STATEMENT).decode('utf-8')
print('MATCH Statement.lean full file', STATEMENT)
compare(extract(problem, 'theorem erdos_1176 :', ' := by'),
        extract(local, 'def erdos_1176 : Prop :=', '\n\n'), 'erdos_1176, proposition')
prefix = 'noncomputable def chromaticCardinal'
compare(extract(vertex, prefix, '\n\n'), extract(local, prefix, '\n\n'), 'chromaticCardinal, signature and body')
