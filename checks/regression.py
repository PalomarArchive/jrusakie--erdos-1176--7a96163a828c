"""Public adaptation of Claude Opus's 44 C3 tests. Use verify.sh --dual."""
import os, shutil, subprocess, sys, tempfile
from pathlib import Path
SRC = Path(__file__).resolve().parents[1]
logs = Path(sys.argv[1]).resolve()
T = Path(tempfile.mkdtemp(prefix='test.',dir=logs))
env = {'PATH': os.environ['PATH'], 'HOME': str(T), 'PYTHONDONTWRITEBYTECODE': '1', 'LC_ALL': 'C.UTF-8', 'TMPDIR': str(T)}
RAICES = subprocess.run(['bash','-c','source "$1"; printf "%s\n" "${roots[@]}"','x',str(SRC/'checks/raices.sh')],
                        capture_output=True, text=True, check=True).stdout.split()
filas = []
n = 0
def copia():
    global n; n += 1
    d = T/f'k{n}'
    shutil.copytree(SRC,d,ignore=shutil.ignore_patterns('.git','.lake','__pycache__'))
    return d
def correr(d, *a, **e):
    p = subprocess.run(a, cwd=d, env={**env, **e}, capture_output=True, text=True)
    s = (p.stdout+p.stderr).strip().splitlines()
    return p.returncode == 0, (s[-1][:150] if s else '')
def caso(grupo, nombre, esperado, res):
    ok, msg = res
    ob = 'acepta' if ok else 'rechaza'
    marca = 'ok' if ob == esperado else ('FALSO POSITIVO' if ob == 'acepta' else 'FALSO NEGATIVO')
    filas.append((grupo, nombre, esperado, ob, marca, msg))
def sus(p, a, b, k=1):
    s = p.read_text()
    if a not in s: raise SystemExit('missing mutation target '+str(p))
    p.write_text(s.replace(a, b, k) if k else s.replace(a, b))
py = sys.executable

# --- 1. inventario y árbol Git
def man(d): return correr(d, py, 'checks/validar.py', 'manifest')
caso('manifest','sin cambios','acepta', man(copia()))
d=copia(); sus(d/'lean/Puente/GCH.lean','(injects 0 1)','(injects 1 0)'); caso('manifest','GCH alterada','rechaza', man(d))
d=copia(); (d/'extra.lean').write_text('axiom x : False\n'); caso('manifest','fichero no listado','rechaza', man(d))
d=copia(); (d/'checks/Interna.lean').unlink(); caso('manifest','fichero ausente','rechaza', man(d))
d=copia(); (d/'vacio').mkdir(); caso('manifest','directorio vacío añadido','rechaza', man(d))
d=copia(); (d/'verify.sh').chmod(0o644); caso('manifest','verify.sh sin bit de ejecución','rechaza', man(d))
d=copia(); sus(d/'lean/Puente/GCH.lean','(injects 0 1)','(injects 1 0)')
import hashlib
nuevo = hashlib.sha256((d/'lean/Puente/GCH.lean').read_bytes()).hexdigest()
L=[(nuevo+'  '+l.split('  ',1)[1]) if l.endswith('  lean/Puente/GCH.lean') else l for l in (d/'SHA256SUMS').read_text().splitlines()]
(d/'SHA256SUMS').write_text('\n'.join(L)+'\n')
caso('manifest','GCH alterada y SHA256SUMS rehecho','rechaza', man(d))
def arb(d): return correr(d, py, 'checks/validar.py', 'sources')
caso('sources','sin cambios','acepta', arb(copia()))
d=copia(); (d/'lean/Conjunta.lean').unlink(); caso('sources','falta el módulo conjunto','rechaza', arb(d))
d=copia(); sus(d/'lean/Erdos1176/Proof/Sentence.lean','(colorable 2 0 3).neg','(colorable 2 0 3)'); caso('sources','Q alterada','rechaza', arb(d))

# --- 2. comparación textual con Formal Conjectures
def cmpfc(d): return correr(d, py, 'checks/compare.py')
caso('compare.py','sin cambios','acepta', cmpfc(copia()))
S='lean/Erdos1176/Statement.lean'
d=copia(); sus(d/S,'G.chromaticCardinal = aleph 1 →\n      ∃','G.chromaticCardinal ≤ aleph 1 →\n      ∃'); caso('compare.py','χ ≤ ℵ₁','rechaza', cmpfc(d))
d=copia(); sus(d/S,'namespace Erdos1176\n','namespace Erdos1176\ndef aleph (_ : ℕ) : Cardinal := Cardinal.aleph 0\n')
caso('compare.py','mismo texto, «aleph» redefinido en el espacio de nombres (ℵ₀ por ℵ₁)','rechaza', cmpfc(d))

# --- 3. informes de axiomas
def ax(d, k, txt):
    p=d/'x.log'; p.write_text(txt); return correr(d, py, 'checks/validar.py', 'axioms', k, 'x.log')
d=copia(); base=(logs/'Joint.log').read_text()
caso('axioms','registro original','acepta', ax(d,'Joint',base))
caso('axioms','sorryAx','rechaza', ax(d,'Joint',base.replace('axioms: [','axioms: [sorryAx, ',1)))
caso('axioms','falta un teorema','rechaza', ax(d,'Joint',base.split('\n',1)[1]))
caso('axioms','teorema repetido con sorryAx detrás','rechaza', ax(d,'Joint',base+base.splitlines()[0].replace('axioms: [','axioms: [sorryAx, ')+'\n'))
caso('axioms','aviso «declaration uses `sorry`» suelto en el registro','rechaza', ax(d,'Joint',"Conjunta.lean:9:8: warning: declaration uses `sorry`\n"+base))
caso('axioms','mensaje de error en el registro','rechaza', ax(d,'Joint',"Conjunta.lean:9:8: error: unknown identifier\n"+base))

# --- 4. registro del replay
C=(logs/'cierre.log').read_text()
def rep(txt, roots=RAICES):
    d=copia(); p=d/'x.log'; p.write_text(txt); return correr(d, py, 'checks/validar.py', 'replay', 'x.log', *roots)
caso('replay','registro original','acepta', rep(C))
caso('replay','unsafe no vacío','rechaza', rep(C.replace('cierre: []','cierre: [Foo]')))
caso('replay','axioma extra','rechaza', rep(C.replace('[Classical.choice,','[sorryAx, Classical.choice,')))
caso('replay','enunciado distinto','rechaza', rep(C.replace('Q (mismo enunciado: true)','Q (mismo enunciado: false)',1)))
caso('replay','raíz ausente en el registro','rechaza', rep(''.join(l for l in C.splitlines(1) if 'by_translations' not in l)))
caso('replay','13 raíces','rechaza', rep(C, RAICES[:-1]))
caso('replay','otra raíz en lugar de by_translations','rechaza', rep(C.replace('Auditoria1176.by_translations','Auditoria1176.pack'), [r.replace('Auditoria1176.by_translations','Auditoria1176.pack') for r in RAICES]))
caso('replay','una segunda ejecución con sorryAx concatenada','rechaza', rep(C+C.replace('[Classical.choice,','[sorryAx, Classical.choice,')))
caso('replay','una segunda lista unsafe no vacía concatenada','rechaza', rep(C+'constantes unsafe o partial en el cierre: [Foo]\n'))
caso('replay','homónimo con prefijo: «Otro.Puente.main_relative_consistency»','rechaza', rep(C.replace(': Puente.main_rel',': Otro.Puente.main_rel')))
caso('replay','cardinal del cierre cambiado (8238 → 17)','rechaza', rep(C.replace('cierre transitivo: 8238','cierre transitivo: 17')))
caso('replay','una traza de shortcut: dependencia de ZFUniverse.consistent_ZFC en el registro','rechaza', rep(C+'dep OAI.PartitionConsistency.ZFUniverse.consistent_ZFC\n'))

# --- 5. cruce de los dos núcleos
D=(logs/'dual.log').read_text()
def con(c, t):
    d=copia(); (d/'c.log').write_text(c); (d/'d.log').write_text(t); return correr(d, py, 'checks/contraste.py','c.log','d.log',*RAICES)
caso('contraste','registros originales','acepta', con(C,D))
caso('contraste','otro cardinal en el segundo','rechaza', con(C,D.replace('closure 8238','closure 8237')))
caso('contraste','los dos con el mismo cardinal falso','rechaza', con(C.replace(': 8238',': 17'),D.replace('closure 8238','closure 17')))
caso('contraste','dep ZFSet','rechaza', con(C,D+'dep ZFSet\n'))
caso('contraste','dep …ZFUniverse.consistent_ZFC','rechaza', con(C,D+'dep OAI.PartitionConsistency.ZFUniverse.consistent_ZFC\n'))
caso('contraste','dep Erdos1176.exists_model (fuera de Main y Final)','rechaza', con(C,D+'dep Erdos1176.exists_model\n'))
caso('contraste','dep PSet','rechaza', con(C,D+'dep PSet\n'))
caso('contraste','dep Erdos1176.Sent.realize_adj (lectura en ZFSet)','rechaza', con(C,D+'dep Erdos1176.Sent.realize_adj\n'))
caso('contraste','TYPE CHANGED al final con BOTH OK previos','rechaza', con(C,D+'type changed Puente.derives_translation\n'))

# --- 6. asertos y python -O
d=copia(); sus(d/'lean/Puente/GCH.lean','(injects 0 1)','(injects 1 0)'); caso('sources','GCH alterada','rechaza', correr(d, py,'checks/validar.py','sources'))
caso('sources','GCH alterada, PYTHONOPTIMIZE=1 heredado del entorno','rechaza', correr(d, py,'checks/validar.py','sources', PYTHONOPTIMIZE='1'))
d=copia(); sus(d/'checks/ordenes.py',"lift=all(B[pi[x]] <= {pi[y] for y in C[x]} for x in P)","lift=True")
def ords(**e):
    p=subprocess.run([py,'checks/ordenes.py'],cwd=d,env={**env,**e},capture_output=True,text=True)
    return p.returncode==0 and p.stdout==(d/'checks/ordenes.json').read_text(), (p.stderr.strip().splitlines() or p.stdout.strip().splitlines())[-1][:120]
caso('ordenes','sin la hipótesis de elevación','rechaza', ords())
caso('ordenes','sin la hipótesis de elevación, PYTHONOPTIMIZE=1','rechaza', ords(PYTHONOPTIMIZE='1'))

g=None
for f in filas:
    if f[0]!=g: g=f[0]; print(f'\n[{g}]')
    print(f'  {f[4]:15} {f[1]} — esperado {f[2]}, obtenido {f[3]}' + (f' · {f[5]}' if f[3]=='rechaza' else ''))
fp=[f for f in filas if f[4]=='FALSO POSITIVO']; fn=[f for f in filas if f[4]=='FALSO NEGATIVO']
print(f'\ncasos {len(filas)} · como se espera {len(filas)-len(fp)-len(fn)} · falsos positivos {len(fp)} · falsos negativos {len(fn)}')
shutil.rmtree(T)
if len(filas)!=44 or fp or fn: raise SystemExit('regression failure')
