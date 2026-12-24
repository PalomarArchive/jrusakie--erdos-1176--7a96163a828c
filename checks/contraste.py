"""Check both complete logs against the pinned closure for this kit."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
from validar import AX, SIZE, dependencies, replay, require

def compare(cierre,dual,*roots):
    replay(cierre,*roots)
    lines=Path(dual).read_text().splitlines()
    require(sorted(lines[:3])==['axiom '+a for a in AX],'dual axioms')
    require(lines[3:4]==[f'closure {SIZE}'],'dual closure size')
    digest=dependencies(lines[4:-1-len(roots)])
    require(lines[-1-len(roots)]=='Lean4Lean added 7448 declarations','dual additions')
    require(lines[-len(roots):]==['BOTH OK '+n for n in roots],'dual target mismatch')
    print('MATCH',len(roots),'targets,',SIZE,'dependencies, SHA-256',digest)
if __name__=='__main__': compare(*sys.argv[1:])
