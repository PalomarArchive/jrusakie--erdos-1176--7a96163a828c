"""Generate and validate expected failures. Run in the scratch Lean root."""
from pathlib import Path
import subprocess as sp,re
D=Path(__file__).resolve().parent
raw=(D/'Independent.lean').read_text()
raw=raw.replace('import Erdos1176\n','import Erdos1176.Proof.Bridge\n').replace('Erdos1176.Main.faithful','Erdos1176.realize_Q_iff_erdos_1176')
sem=(D/'Semantica.lean').read_text()
cases=[
('Swap','∃ (vc : VColor),\n            ∀ (ec : EColor),','∀ (ec : EColor),\n            ∃ (vc : VColor),'),
('Chi','fcCard G = aleph 1','fcCard G ≤ aleph 1'),
('Edges','mk EColor = aleph 1','mk EColor = aleph 0'),
('Vertices','≤ aleph 0','≤ aleph 1'),
('OneEnd','c_vert v = vc','c_vert u = vc')]
typed=[('NoGCH','Puente.GCH, Q.neg','Q.neg'),
       ('Positive','Puente.GCH, Q.neg','Puente.GCH, Q'),
       ('NoChoice','SetLanguage.ZF ∪ {SetLanguage.AC}','SetLanguage.ZF'),
       ('Premise','(¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) .bot) →','(¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Q}) .bot) →')]
def run(name,src):
 p=Path(name+'.lean'); p.write_text(src)
 pr=sp.run(['lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false',p.name],stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
 Path(name+'.log').write_text(pr.stdout)
 return pr
def check(b,msg):
 if not b: raise SystemExit(msg)
def replace(s,b,a):
 check(b in s, 'pattern missing '+b)
 return s.replace(b,a,1)
p=run('Baseline',raw)
check(p.returncode==0 and "'Audit1176.independent' depends on axioms: [propext, Classical.choice, Quot.sound]" in p.stdout,p.stdout[:850])
print('baseline OK',flush=True)
src='import Puente.Godel\nimport Erdos1176.Proof.Bridge\n'
expected={}
for nm,x,y in cases:
 body=replace(raw,x,y).split('\n',1)[1].replace('Audit1176','Changed'+nm).replace('#print axioms independent','')
 expected[nm]=(src.count('\n')+body[:body.index('Erdos1176.realize_Q_iff_erdos_1176.trans')].count('\n')+1,'Iff.rfl')
 src+=body
src+='open OAI.PartitionConsistency Erdos1176.Sent\n'
for nm,x,y in typed:
 sig='example '+sem.split('theorem using_closed_proofs',1)[1].split(':=',1)[0].strip()
 sig=replace(sig,x,y)
 src+=sig+' :=\n'
 expected[nm]=(src.count('\n')+1,'using_closed_proofs')
 src+='  Auditoria1176.using_closed_proofs\n'
src+='example : OAI.PartitionConsistency.Formula.Realize ZFUniverse.E.{0} Fin.elim0 Puente.GCH ↔\n  ∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ → 2 ^ κ = κ :=\n'
expected['Cardinal']=(src.count('\n')+1,'gch_exact')
src+='  Auditoria1176.gch_exact\n'
joint=(D.parent/'lean/Conjunta.lean').read_text().split('theorem same_sentences',1)[1].split(':=',1)[0].strip()
for nm,x,y in [
 ('WrongSign','Puente.GCH, Erdos1176.Sent.Q}', 'Puente.GCH, Erdos1176.Sent.Q.neg}'),
 ('NoPositiveGCH','Puente.GCH, Erdos1176.Sent.Q}', 'Erdos1176.Sent.Q}'),
 ('WrongTheory','SetLanguage.ZF ∪ {SetLanguage.AC}', 'SetLanguage.ZF'),
 ('SameExtension','Puente.GCH, Erdos1176.Sent.Q}', 'Puente.GCH, Erdos1176.Sent.Q, Erdos1176.Sent.Q.neg}')]:
 src+='example '+replace(joint,x,y)+' :=\n'
 expected[nm]=(src.count('\n')+1,'both_relative_consistencies')
 src+='  Positiva.both_relative_consistencies\n'
src='import Semantica\nimport Conjunta\n'+src
p=run('Changed',src)
check(p.returncode==1,'expected ordinary elaboration failure, got '+str(p.returncode))
blocks=re.split(r'(?m)^Changed\.lean:(\d+):\d+: error[^:]*:',p.stdout)
errs=dict(zip(map(int,blocks[1::2]),blocks[2::2]))
for nm,(n,needle) in expected.items():
 n+=2
 t=errs.get(n,'')
 check(needle in t and 'type mismatch' in t.lower(),nm+' failed at unexpected location or reason: '+str(n)+' '+t[:220])
 print(nm,n,'REJECTED as planned')
check(len(errs)==len(expected) and len(blocks)==1+2*len(expected), 'unexpected diagnostics')
