"""Generate two independent elaboration checks from the compared FC files."""
from pathlib import Path
import sys
p=Path(sys.argv[1])
v=(p/'Vertex.lean.txt').read_text()
g=(p/'1176.lean.txt').read_text()
defn='noncomputable def chromaticCardinal'
card=(defn+v.split(defn,1)[1].split('\n\n',1)[0]).replace('chromaticCardinal','fcCard')
body=g.split('theorem erdos_1176 :',1)[1].split(' := by',1)[0].replace('G.chromaticCardinal','fcCard G')
s="""import Erdos1176
-- Adapted from Formal Conjectures, Apache 2.0. See NOTICE.
open Cardinal OAI.PartitionConsistency OAI.PartitionConsistency.Formula
namespace Audit1176
"""+card+"""
def fc : Prop :="""+body+"""
theorem independent.{u} :
    Realize ZFUniverse.E.{u} Fin.elim0 Erdos1176.Sent.Q ↔ fc.{u} :=
  Erdos1176.Main.faithful.trans Iff.rfl
#print axioms independent
end Audit1176
"""
if s.count('≤ aleph 0')!=1: raise SystemExit('unexpected FC source')
Path('Independent.lean').write_text(s)
Path('Mutation.lean').write_text(s.replace('≤ aleph 0','≤ aleph 1'))
