"""Finite stress test of Lemma 11 for one pair. This is not a reduction."""
from itertools import product,combinations
from collections import Counter
import json
def parts(n):
    if n==1:yield (0,);return
    for v in parts(n-1):
        for x in range(max(v)+2):yield v+(x,)
def subsets(A):
    for n in range(len(A)+1):yield from map(frozenset,combinations(A,n))
def frc(x,D,cone):
    return {i for i,v in enumerate([not (cone[x]&D),all(cone[y]&D for y in cone[x])]) if v}
stats=Counter()
counter={}
for n in range(1,5):
    P=tuple(range(n))
    # Take a linear extension with top first. a <= b means a strengthens b.
    edges=[(a,b) for a in P for b in P if a>b>0]
    for e in subsets(edges):
        C=[frozenset(a for a in P if b==0 or a==b or (a,b) in e) for b in P]
        if any(not C[y]<=C[x] for x in P for y in C[x]):continue
        stats['orders']+=1
        for Q in subsets(P):
            if 0 not in Q:continue
            B={x:C[x]&Q for x in Q}
            for pi in product(*( [x] if x in Q else [y for y in Q if x in C[y]] for x in P )):
                if any(pi[y] not in B[pi[x]] for x in P for y in C[x]):continue
                lift=all(B[pi[x]] <= {pi[y] for y in C[x]} for x in P)
                for k in parts(n):
                    linked=all(C[x]&C[y] for x in P for y in P if k[x]==k[y])
                    for Z in subsets(P):
                        hereditary=all(C[x]<=Z for x in Z)
                        for D in product(*([y for y in Z if k[y]==i] for i in sorted({k[x] for x in Z}))):
                            early=set(D)<=Q
                            bad=[label for label,ok in zip(['lift','linked','hereditary','early'],[lift,linked,hereditary,early]) if not ok]
                            if len(bad)>1:continue
                            N={w for w in Q if any(w in C[d] for d in D)}
                            for x in P:
                                diff=frc(pi[x],N,B)-frc(x,Z,C)
                                if not bad:
                                    stats['valid_cases']+=1
                                    if diff: raise SystemExit('projection failed')
                                elif diff:
                                    counter.setdefault(bad[0],dict(cones=list(map(sorted,C)),Q=sorted(Q),pi=pi,k=k,Z=sorted(Z),D=D,x=x,bit=min(diff)))
if len(counter)!=4: raise SystemExit('missing counterexample')
print(json.dumps(dict(stats=stats,examples=counter),sort_keys=True))
