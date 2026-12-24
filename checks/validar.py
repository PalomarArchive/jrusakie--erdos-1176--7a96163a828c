"""Small fail-closed checks for the public source and proof artifacts. Python >= 3.9."""
from pathlib import Path
import hashlib,json,subprocess,re,sys

def require(cond,why):
    if not cond: raise SystemExit(why)

def sources():
    files = sorted([*Path('lean').glob('*.lean'), *Path('checks').rglob('*.lean'),
                    *(p for name in ('Erdos1176','Puente','Positiva','OAI')
                      for p in (Path('lean')/name).rglob('*.lean'))])
    body = ''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.as_posix()+'\n' for p in files)
    require(hashlib.sha256(body.encode()).hexdigest()=='e4a9c68149d930adb9ccc51542446521f9788f20407e79a8d3fb8768e3ffc7b6','unexpected Lean source inventory')
    print('LEAN SOURCES OK',len(files))

def manifest():
    import os
    sums=Path('SHA256SUMS')
    rows=[line.split('  ',1) for line in sums.read_text().splitlines()]
    names={f for _,f in rows}
    require(len(names)==len(rows),'duplicated manifest entry')
    require(Path('verify.sh').stat().st_mode & 0o100,'verify.sh not executable')
    found=set()
    for base,dirs,files in os.walk('.'):
        for d in list(dirs):
            path=Path(base)/d
            if path in [Path('.git'),Path('lean/.lake')]:
                dirs.remove(d)
            elif d=='__pycache__' and not path.is_symlink():
                dirs.remove(d)
            else:
                require(not path.is_symlink() and any(path in Path(n).parents for n in names),'unexpected directory '+str(path))
        for f in files:
            path=Path(base)/f
            if path==Path('.git'):continue
            require(not path.is_symlink() and path.is_file(),'unexpected file '+str(path))
            if path!=sums:found.add(path.as_posix())
    require(found==names,'unlisted or missing: '+str(found^names))
    for digest,name in rows:
        require(hashlib.sha256(Path(name).read_bytes()).hexdigest()==digest,'digest '+name)
    sources()
    print('MANIFEST OK',len(rows))

def deps():
    ps=json.loads(Path('lake-manifest.json').read_text())['packages']
    require(len(ps)==9,'expected nine fixed packages')
    for p in ps:
        repo=Path('.lake/packages')/p['name']
        sha=subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD'],text=True).strip()
        require(sha==p['rev'],'revision '+p['name'])
        subprocess.run(['git','-C',str(repo),'diff','--quiet','HEAD','--'],check=True)
        print(p['name'],sha)

expected={
'Check':'Erdos1176.Main.faithful Erdos1176.Main.small_forcing Erdos1176.Main.exists_model Erdos1176.Main.not_provable Erdos1176.Final.consistent_not_Q',
'Audit':'Audit1176.closed Audit1176.binary Audit1176.certificate',
'Transfer':'Audit1176.rel_spec Audit1176.transfer1176',
'Palette':'Audit1176.Palette.finite Audit1176.Palette.sharp Audit1176.Palette.linked_obstruction',
'Independent':'Audit1176.independent',
'Calculo':'C3.consistente_iff C3.deriva_iff C3.libre C3.separa C3.ciego',
'Especificacion':'C3.Q_lit C3.GCH_lit C3.noQ_lit C3.AC_lit C3.ZFC_lit',
'SemanticaFinal':'C3.semantica_final',
'Final':'Positiva.zfc_derives_forceable_Q Positiva.gch_derives_forceable_Q Positiva.relative_consistency_GCH_Q Positiva.positive_relative_consistency Positiva.both_relative_consistencies Positiva.independence Positiva.derives_translation_Q Positiva.refutes_translation_Q',
'Conjunta':'Auditoria1176.same_sentences Auditoria1176.integrated Auditoria1176.by_translations Auditoria1176.independence_base',
'Puente':'Puente.main_relative_consistency Puente.derives_translation Puente.refutes_translation',
'Semantica':'Auditoria1176.gch_exact Auditoria1176.using_closed_proofs',
'Testigo':'Auditoria1176.graphFacts_of Auditoria1176.graph_in_extension',
'Interfaz':'Auditoria1176.pack Auditoria1176.translate_separate Auditoria1176.both_if',
'Interna':'Auditoria1176.gch_successor Auditoria1176.via_translation Auditoria1176.with_GCH',
'Esquemas':'Auditoria1176.inventory Auditoria1176.separation_check Auditoria1176.replacement_check',
'PrefixTests':'PrefixTests.hit_iff PrefixTests.test_iff',
'Obstruccion':'LateFill.finite_stage LateFill.impossible',
'NamedEdges':'Second1176.named_edges Second1176.joint'}
expected['Joint']=' '.join(expected[k] for k in ('Puente','Final','Interfaz','Conjunta'))
def axioms(kind,path):
    s=Path(path).read_text()
    require(not re.search(r'\b(?:sorry\w*|admit|error)\b',s,re.I),'unexpected diagnostic')
    pairs=re.findall(r"^'([^'\n]+)' depends on axioms: \[(.*?)\]$",s,re.M)
    empty=re.findall(r"^'([^'\n]+)' does not depend on any axioms$",s,re.M)
    names=[k for k,_ in pairs]+empty
    require(sorted(names)==sorted(expected[kind].split()),'wrong set of theorems '+str(names))
    for k,a in pairs:
        require(set(a.split(', '))<={'propext','Quot.sound','Classical.choice'},'axioms '+k)
    if kind=='Check':
        require(not empty and all(sorted(a.split(', '))==AX for _,a in pairs),'baseline axioms changed')
    if kind in {'PrefixTests','Obstruccion'}:require(not pairs,'unexpected axioms '+kind)
    print('AXIOMS OK',kind)
SIZE=8238
TRACE='d6cfc424be504a0c822103ef84b613ed0575bb35bab6f0c309780d2b335dbdb6'
AX=['Classical.choice','Quot.sound','propext']

def dependencies(lines):
    require(not any('ZFUniverse' in n or 'consistent_ZFC' in n for n in lines),'inspect ZFUniverse or consistent_ZFC dependency')
    require(len(lines)==len(set(lines))==SIZE and all(n.startswith('dep ') for n in lines),'unexpected dependency list')
    digest=hashlib.sha256(('\n'.join(sorted(lines))+'\n').encode()).hexdigest()
    require(digest==TRACE,'dependency names changed; inspect before repinning')
    return digest

def replay(path,*roots):
    lines=Path(path).read_text().splitlines()
    require(len(roots)==len(set(roots))==14 and set(roots)==set((expected['Puente']+' '+expected['Conjunta']+' '+expected['Final']).split())-{'Positiva.relative_consistency_GCH_Q'},'unexpected roots')
    require(len(lines)>=5+len(roots),'incomplete replay')
    require(re.fullmatch(r'constantes en el entorno importado: [0-9]+',lines[0]),'missing environment')
    require(lines[1]==f'cierre transitivo: {SIZE} constantes','unexpected closure size')
    m=re.fullmatch(r'axiomas en el cierre: \[(.*?)\]',lines[2])
    require(m and sorted(m[1].split(', '))==AX,'replay axioms')
    require(lines[3]=='constantes unsafe o partial en el cierre: []','unsafe or partial')
    digest=dependencies(lines[4:-1-len(roots)])
    require(lines[-1-len(roots):-1]==[f'aceptado por el núcleo desde cero: {n} (mismo enunciado: true)' for n in roots],'missing or changed target')
    require(re.fullmatch(r'replay completo en [0-9]+ s',lines[-1]),'bad replay ending')
    print('CLOSURE OK',SIZE,digest)
if __name__=='__main__':
    {'manifest':manifest,'sources':sources,'deps':deps,'axioms':axioms,'replay':replay}[sys.argv[1]](*sys.argv[2:])
