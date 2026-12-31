"""Compute the latest reachable size-16 cut of each reference linear circuit.
Use a different representation of the output circuit with a known 16-way cut."""
from material4 import *
from itertools import permutations
from collections import deque

def max_cut(stage,prefix):
    # Split vertices into in/out, with capacity one. All other arcs have large capacity.
    arcs=defaultdict(dict)
    def edge(u,v,c=100):
        arcs[u][v]=c;arcs[v][u]=0
    names=[f'{prefix}_{i}' for i in range(16)]
    for i in names:edge('source','i'+i)
    for a in stage['instructions']:
        d=a['dst']
        names.append(d)
        for x in (['x'] if a['op']=='scale' else ['x1','x2']):
            edge('o'+a[x],'i'+d)
            edge('i'+d,'i'+a[x])
    for x in names:edge('i'+x,'o'+x,1)
    for a in stage['outputs']:edge('o'+a['var'],'sink')
    # Find augmenting paths backwards from sink. The last set of visited vertices
    # is the smallest possible sink side, so the conversion can use every safe gate.
    n=0
    while True:
        todo=deque(['sink']);par={'sink':None}
        while todo:
            u=todo.popleft()
            for v in arcs[u]:
                if arcs[v][u]>0 and v not in par:par[v]=u;todo.append(v)
        if 'source' not in par:break
        n+=1
        x='source'
        while x!='sink':
            y=par[x];arcs[x][y]-=1;arcs[y][x]+=1;x=y
    cut=[x for x in names if 'i'+x not in par and 'o'+x in par]
    assert len(cut)==n==16
    new={x:f'e{prefix}_{i}' for i,x in enumerate(cut)}
    phi=dict(instructions=[],outputs=[dict(idx=i,var=x,coef='1') for i,x in enumerate(cut)])
    residual=dict(instructions=[],outputs=deepcopy(stage['outputs']))
    for op in deepcopy(stage['instructions']):
        if 'i'+op['dst'] in par:
            for k in (['x'] if op['op']=='scale' else ['x1','x2']):op[k]=new.get(op[k],op[k])
            residual['instructions'].append(op)
        else:phi['instructions'].append(op)
    for x in residual['outputs']:x['var']=new.get(x['var'],x['var'])
    return phi,residual

def wmap(src,dst):
    def supports(M):
        return sorted(tuple(j for j,c in enumerate(r) if c) for r in M)
    targ=supports(dst)
    for x,z in product(permutations(range(4)),repeat=2):
        perm=[4*x[j//4]+z[j%4] for j in range(16)]
        S=[tuple(r[j] for j in perm) for r in src]
        if supports(S)!=targ:continue
        for h in product([1,-1],repeat=6):
            u,v=(1,)+h[:3],(1,)+h[3:]
            mv=[tuple(c*u[i//4]*v[i%4] for i,c in enumerate(r)) for r in S]
            if sorted(map(canon,mv))==sorted(map(canon,dst)):
                return perm,[u[j//4]*v[j%4] for j in range(16)],mv
    raise ValueError('W mapping')

def mapped_w(label):
    d=json.loads(ref.read_text())
    t,_=stages(label,2);t0,_=stages('204f',2)
    perm,sg,mv=wmap(t0,t)
    wt=d['Wt_tilde'];phi=d['Phi_C']
    ids={canon(r):i for i,r in enumerate(t)}
    assert len(ids)==48
    for a in wt['instructions']:
        for k in '12':
            x=a['x'+k]
            if x.startswith('p_'):
                row=mv[int(x[2:])];j=ids[canon(row)]
                a['x'+k]=f'p_{j}'
                if row!=t[j]:a['s'+k]*=-1
    for a in phi['outputs']:
        j=perm.index(a['idx']);a['idx']=j;a['coef']=str(sg[j]*int(a['coef']))
    return phi,wt

def stages_for(label,k,file=None):
    p='abc'[k];e='e'+p
    if file is None:
        if k==2:return mapped_w(label)
        s=json.loads((std/('4x4x4_48_'+label+'_slp.json')).read_text())
        return max_cut(s['pre_'+p.upper()],p)
    t,a,h,b=[[tuple(v) for v in stage] for stage in json.loads(Path(file).read_text())]
    phi=synth_fwd([(f'{p}_{i}',v) for i,v in enumerate(units)],list(enumerate(h)),a,True,'phi'+p)
    rem=synth_fwd([(f'{e}_{i}',v) for i,v in enumerate(h)],list(enumerate(t)),b,True,'rem'+p)
    def prune(s):
        live={x['var'] for x in s['outputs']}
        for op in reversed(s['instructions']):
            if op['dst'] in live:
                for name in (['x'] if op['op']=='scale' else ['x1','x2']):live.add(op[name])
        s['instructions']=[a for a in s['instructions'] if a['dst'] in live]
    prune(phi);prune(rem)
    if k==2:
        phi=t_transpose(phi,'c',16,16,'ec','phiw')
        rem=t_transpose(rem,'ec',16,48,'p','remw')
    return phi,rem

def candidates(label,more=True):
    opts=[]
    for k in range(3):
        codes={}
        files=sorted((HERE/'work').glob(f'cut_{label}_{k}_*.json')) if more else []
        for p in [None]+files:
            try:a,b=stages_for(label,k,p)
            except ValueError as exc:
                if str(exc)=='W mapping':print(label,'no map');continue
                raise
            key=(len(a['instructions']),len(b['instructions']))
            codes.setdefault(key,(a,b,p.name if p else 'base'))
        opts.append(codes)
        print(label,k,list(codes),flush=True)
    results=[]
    for keys in product(*opts):
        if min(x[0] for x in keys)==0 or sum(sum(x) for x in keys)>=204:continue
        if any(t==sum(map(sum,keys)) and r<=sum(k[1] for k in keys) for t,r,_,_ in results):continue
        d=dict(field='Q',m=4,k=4,n=4,rank=48,d_A=16,d_B=16,d_C=16,provenance='r10_codex, PLinOpt '+label+' + rank-16 interface synthesis')
        record=[]
        for k,x in enumerate(keys):
            d['Phi_'+'ABC'[k]],d[['U','V','Wt'][k]+'_tilde'],f=deepcopy(opts[k][x])
            record.append(f)
        sign(d)
        ok,msg,v=vf.verify_factored_slp_data(d,'Q')
        assert ok,msg
        assert v['total_one_level_ops']==sum(map(sum,keys))
        results.append((v['total_one_level_ops'],v['residual_ops'],d,record))
    return results

if __name__=='__main__':
    choices=[]
    for label in ['201','201-balanced','202']:
        choices+=candidates(label)
    for tot in [201,202,203]:
        options=[x for x in choices if x[0]==tot]
        if not options:continue
        _,r,d,record=min(options,key=lambda x:x[1])
        print('best',tot,r,d['provenance'],record,flush=True)
        (HERE/'work'/f'best_{tot}_{r}.json').write_text(json.dumps(d,separators=(',',':'))+'\n')
