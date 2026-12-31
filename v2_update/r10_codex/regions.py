from build import *
from collections import Counter
from itertools import combinations
def signed(v,s,w):
    z=tuple(a+s*b for a,b in zip(v,w))
    return canon(z) if any(z) else None
def show(x):
    return ''.join(('+' if a>0 else '-')+chr(i+65) for i,a in enumerate(x) if a)
def inspect(t,h):
    known={tuple(int(i==j) for i in range(25)) for j in range(25)}
    target=set(map(canon,t))
    S=known|target
    edges=[(a,b,c) for a in S for b in S if a<b for s in (1,-1) if (c:=signed(a,s,b)) and c>b and c in S]
    def close(k):
        ex=True
        while ex:
            ex=False
            for e in edges:
                if sum(x in k for x in e)==2:
                    k.update(e);ex=True
        return k
    close(known)
    rem=target-known
    print('missing',len(rem),'for',len(h),'helpers')
    parts=[]
    for x in rem:
        p=close(known|{x})-known
        if p not in parts:parts.append(p)
    for p in sorted(parts,key=len):
        print(len(p),*(show(x) for x in sorted(p)[:9]))
    avail={signed(a,s,b) for a,b in combinations(known,2) for s in (1,-1)}
    hits=Counter(signed(x,s,y) for x in rem for y in known for s in (1,-1) if signed(x,s,y) in avail)
    print('cand',len(hits),hits.most_common(1))
    cnt=Counter()
    for z in hits:
        hit=close({x for x in rem for s in (1,-1) if signed(x,s,z) in known}|known)-known
        cnt[len(hit)]+=1
        if len(hit)>3:print('helper',show(z),'reaches',len(hit))
    print('hist',sorted(cnt.items()))
for t,h in extract(json.loads((ROOT/'r09_codex/slp_Z.json').read_text())):inspect(t,h)
