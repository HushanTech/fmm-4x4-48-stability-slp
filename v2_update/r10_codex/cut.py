"""Two-stage synthesis with an invertible 16-register cut. Lazy clauses exclude unfounded cycles."""
import json,sys,time,random
from collections import Counter,defaultdict
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from pysat.solvers import Glucose3
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
std=ROOT/'r04/track_d_slp_catalogue/upstream_plinopt_ref'
ref=ROOT/'r06/track_2_slp_frontier/r06_4x4x4_r48_Q_d16_factored_slp.json'
units=[tuple(2*int(i==j) for i in range(16)) for j in range(16)]
def canon(a):
    return a if next((x for x in a if x),0)>=0 else tuple(-x for x in a)
def comb(a,b,i,j):return tuple(i*x+j*y for x,y in zip(a,b))
def evaluate(st,reg,pool):
    r=reg.copy()
    for x in st['instructions']:
        if x['op']=='scale':
            v=tuple(F(y)*F(x['coef']) for y in r[x['x']])
            assert all(y.denominator==1 for y in v)
            v=tuple(map(int,v))
        else:v=comb(r[x['x1']],r[x['x2']],x['s1'],x['s2'])
        pool.add(canon(v));r[x['dst']]=v
    return [tuple(int(o['coef'])*x for x in r[o['var']]) for o in sorted(st['outputs'],key=lambda o:o['idx'])]
def transpose(st,reg,pool,rng,ip,n):
    tab=defaultdict(list)
    for o in st['outputs']:tab[o['var']].append(tuple(int(o['coef'])*x for x in reg[o['idx']]))
    def collapse(key):
        v=tab[key];rng.shuffle(v)
        z=v[0]
        for a in v[1:]:
            z=comb(z,a,1,1)
            pool.add(canon(z))
        return z
    for op in reversed(st['instructions']):
        z=collapse(op['dst'])
        assert op['op']=='add'
        for j in '12':tab[op['x'+j]].append(tuple(x*op['s'+j] for x in z))
    return [collapse(f'{ip}_{i}') for i in range(n)]
def stages(label,k,it=1):
    p=ref if label=='204f' else std/('4x4x4_48_'+label+'_slp.json')
    s=json.loads(p.read_text())
    pool=set(units)
    if k<2:
        a='ab'[k];reg={f'{a}_{i}':r for i,r in enumerate(units)}
        if label=='204f':
            u=evaluate(s['Phi_'+a.upper()],reg,pool)
            target=evaluate(s['UV'[k]+'_tilde'],{f'e{a}_{i}':r for i,r in enumerate(u)},pool)
        else:target=evaluate(s['pre_'+a.upper()],reg,pool)
    else:
        for j in range(it):
            rng=random.Random(j)
            if label=='204f':
                u=transpose(s['Phi_C'],units,pool,rng,'ec',16)
                target=transpose(s['Wt_tilde'],u,pool,rng,'p',48)
            else:target=transpose(s['post_C'],units,pool,rng,'p',48)
    assert all(canon(t) in pool for t in target) and len(target)==48
    return target,pool
def plus(pool):
    c=Counter()
    for a,b in combinations(sorted(pool),2):
        for s in (1,-1):c[canon(comb(a,b,1,s))]+=1
    return c
class Problem:
    def __init__(self,target,pool,cap,total,limit):
        self.P=P=IDPool()
        v=P.id
        self.s=s=Glucose3()
        clause=s.add_clause
        def bound(lst,n):
            if n<len(lst):
                assert n>=0
                for c in CardEnc.atmost(lst,bound=n,vpool=P,encoding=EncType.seqcounter).clauses:clause(c)
        V=self.V=sorted(pool)
        n=len(V);allv=range(n);idx={a:i for i,a in enumerate(V)}
        E=self.E={idx[x] for x in units}
        T={idx[canon(x)] for x in target}
        cut=self.cut=[v(('c',i)) for i in allv]
        A,B=self.nodes=[[v((t,i)) for i in allv] for t in 'ab']
        cost=[];res=[]
        for i in allv:
            if i in E:clause([A[i]])
            if i in T:clause([B[i]])
            clause([-cut[i],A[i]]);clause([-cut[i],B[i]])
            if i not in E|T:
                z=v(('extra',i))
                clause([-A[i],z]);clause([-B[i],z]);cost.append(z)
            rep=v(('twice',i))
            clause([-A[i],-B[i],cut[i],rep]);cost.append(rep)
            z=v(('op',i));clause([-B[i],cut[i],z]);res.append(z)
        bound(cut,16)
        bound(cost,total-(len(E|T)-16))
        bound(res,limit)
        bound([A[i] for i in allv if i not in E],cap)
        # Enumerate signed integer edges. scale-by-half and doubling are both charged.
        self.edges=edges=[[] for _ in V]
        for i,a in enumerate(V):
            d=tuple(2*x for x in a)
            if d in idx:edges[i].append((idx[d],));edges[idx[d]].append((i,))
            for j in range(i):
                for t in (1,-1):
                    b=canon(comb(a,V[j],1,t))
                    if b in idx:edges[idx[b]].append((i,j))
        self.gates=[]
        for t,x in enumerate([A,B]):
            m={}
            for i in allv:
                if not t and i in E:continue
                cl=[-x[i]]+([cut[i]] if t else [])
                for parents in edges[i]:
                    if parents not in m:
                        m[parents]=v(('pair',t,parents))
                        for j in parents:clause([-m[parents],x[j]])
                    cl.append(m[parents])
                clause(cl)
            self.gates.append(m)
        self.limit=limit
    def solve(self,budget=1.0):
        V,E,s=self.V,self.E,self.s
        start=time.monotonic()
        for trial in range(1000):
            s.conf_budget(12000)
            r=s.solve_limited()
            if r==False:return 'none'
            if time.monotonic()-start>budget:return 'timeout'
            if r is None:continue
            model=set(s.get_model())
            get=lambda v:{i for i,x in enumerate(v) if x in model}
            I=get(self.cut)
            ids=list(map(get,self.nodes))
            done=True
            for t,avail in enumerate(ids):
                have=(I if t else E).copy()
                while True:
                    c=len(have)
                    for i in avail-have:
                        if any(all(j in have for j in edge) for edge in self.edges[i]):have.add(i)
                    if len(have)==c:break
                if have==avail:continue
                done=False
                miss=avail-have
                oth={self.gates[t][e] for i in miss for e in self.edges[i] if miss.isdisjoint(e)}
                if t:oth.update(self.cut[i] for i in miss)
                for i in miss:s.add_clause([-self.nodes[t][i]]+sorted(oth))
            if done:
                assert len(I)==16
                return [[V[i] for i in sorted(w)] for w in [ids[0],I,ids[1]]]
        return 'limit'
    def close(self):self.s.delete()

def trycut(label,k,pool,total,limit,cap=25,budget=1.0):
    target,_=stages(label,k)
    p=Problem(target,pool,cap,total,limit)
    r=p.solve(budget);p.close()
    info=[label,k,len(pool),total,limit]
    if isinstance(r,str):print(*info,r,flush=True);return None
    a,h,b=r;cost=(len(a)-16,len(b)-16)
    print(*info,'found',cost,flush=True)
    f=HERE/'work'/f'cut_{label}_{k}_{sum(cost)}_{cost[1]}.json'
    f.write_text(json.dumps([target,a,h,b]))
    return cost

if __name__=='__main__':
    for k in range(3):
        z={};pools={}
        for nm in ['201','201-balanced','202','203','204f']:
            t,p=stages(nm,k)
            z[nm]={canon(v) for v in t}
            pools[nm]=p
            print('pool',nm,k,len(p)-16,len(z[nm]&set(units)),len(z[nm]),'matches',len(z['201']&z[nm]),flush=True)
        for nm in ['201','201-balanced','204f']:
            total=len(pools[nm])-16
            for extra in [0,1]:
                for r in ([44,45,46,48,50,53] if k<2 else [48,49,50,51,54,56]):
                    if trycut(nm,k,pools[nm],total+extra,r,budget=.6):break
