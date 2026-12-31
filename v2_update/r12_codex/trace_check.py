"""Independently check orientation, dependency closure and the transposition count."""
from itertools import combinations_with_replacement
from copy import deepcopy
from cold import guard

def norm(row):
    s=next((v for v in row if v),0)
    guard(s!=0,'empty vector')
    return tuple(row if s>0 else (-x for x in row))

def parse(path):
    raw=iter(path.read_text().splitlines())
    blocks=[]
    for axis in range(3):
        n=int(next(raw))
        guard(0<=n<=93,'extra nodes')
        rows=[list(map(int,next(raw).split())) for j in range(93+n)]
        guard(all(len(row)==25 for row in rows),'width')
        blocks.append((rows[:93],rows[93:]))
    guard(next(raw,None) is None,'trailing rows')
    return blocks

def orient(graph,d):
    parity=[1]*93
    for (rows,_),side in zip(graph,'UVW'):
        for j,(x,y) in enumerate(zip(rows,d[side])):
            if x!=y:
                guard(x==[-a for a in y],'signed direction')
                parity[j]*=-1
    guard(parity==[1]*93,'rank-one sign')

def replay(path,d,stages):
    units={tuple(int(i==j) for j in range(25)) for i in range(25)}
    x=parse(path)
    orient(x,d)
    m=deepcopy(x)
    m[2][0][0]=[-v for v in m[2][0][0]]
    try:orient(m,d)
    except ValueError as e:guard(str(e)=='rank-one sign','parity detection')
    else:raise ValueError('graph polarity mutation accepted')
    stats=[]
    for i,(target,extra) in enumerate(x):
        aims=set(map(norm,target))
        aux=set(map(norm,extra))
        guard(len(aux)==len(extra) and not (units|aims)&aux,'auxiliary')
        pending=(aims|aux)-units
        count=len(pending)
        guard(stages[i]==count+(68 if i==2 else 0),'transpose cost')
        have=units.copy()
        while pending:
            hit=set()
            for l,r in combinations_with_replacement(have,2):
                for s in (1,-1):
                    p=tuple(a+s*b for a,b in zip(l,r))
                    if any(p) and norm(p) in pending:hit.add(norm(p))
            guard(hit,'ungrounded graph')
            have.update(hit)
            pending.difference_update(hit)
        stats.append(dict(distinct_targets=len(aims),unit_targets=len(aims&units),helpers=len(aux),gates=count))
    return dict(graph_verified=True,rank_one_orientations=93,transpose_overhead=68,per_side=stats)
