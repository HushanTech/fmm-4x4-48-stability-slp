import json,sys
from collections import Counter
from pathlib import Path
sys.path.insert(0,'r07_pi')
from slp_core import extract,cost,canon
doc=json.loads(Path('r09_codex/slp_Z.json').read_text())
data=extract(doc)
print(cost(data))
def show(r):
    return ''.join(('+' if x>0 else '-')+chr(i+65) for i,x in enumerate(r) if x)
def triples(t):
    z={canon(e):i for i,e in enumerate(t)}
    for i,a in enumerate(t):
        for j,b in enumerate(t[:i]):
            for s in (-1,1):
                c=tuple(x+s*y for x,y in zip(a,b))
                if any(c) and z.get(canon(c),-1)>i:
                    yield (i,j,z[canon(c)])
for k,(t,h) in enumerate(data):
    if k==2:
        t[:]=[tuple(x[5*(i%5)+i//5] for i in range(25)) for x in t]
        h[:]=[tuple(x[5*(i%5)+i//5] for i in range(25)) for x in h]
    cnt=Counter(map(canon,t))
    print(k,'target count',len(cnt),'weight',Counter(sum(map(abs,x)) for x in cnt),'helpers',len(h),'triples',len(list(triples(list(cnt)))))
    print('repeated:',[(show(x),v) for x,v in cnt.items() if v>1])
    print('helpers:',*map(show,h))
for i in range(93):
    print(i,*(show(d[0][i]) for d in data))
