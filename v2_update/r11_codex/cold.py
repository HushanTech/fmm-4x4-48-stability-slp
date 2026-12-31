"""Independent verifier. Use scalar basis probes and evaluate all 625 matrix-unit products."""
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
from fractions import Fraction

def guard(condition,label):
    if not condition:raise ValueError(label)

def load(path):
    def unique(pairs):
        obj=dict(pairs)
        guard(len(obj)==len(pairs),'duplicate keys')
        return obj
    return json.loads(Path(path).read_text(),object_pairs_hook=unique)

def shape(d):
    guard(all(type(d.get(k))==int and d[k]==v for k,v in zip(('m','k','n','rank'),(5,5,5,93))) and d['field']=='Z','shape')

def compile_stage(st,prefix,n,m):
    guard(set(st)=={'instructions','outputs'},'stage')
    table={f'{prefix}_{i}':i for i in range(n)}
    ops=[]
    for a in st['instructions']:
        guard(set(a)=={'op','s1','s2','x1','x2','dst'} and a['op']=='add','op')
        x,y=a['x1'],a['x2']
        d=a['dst']
        guard(type(d)==str and d and d not in table and x in table and y in table,'SSA')
        a,b=a['s1'],a['s2']
        guard(type(a)==type(b)==int and (a,b) in ((1,1),(1,-1),(-1,1)),'sign')
        ops.append((table[x],table[y],a,b))
        table[d]=len(table)
    read=[None]*m
    for o in st['outputs']:
        guard(set(o)=={'idx','coef','var'} and o['coef']=='1','alias')
        i=o['idx']
        guard(type(i)==int and 0<=i<m and read[i] is None and o['var'] in table,'index')
        read[i]=table[o['var']]
    guard(None not in read,'missing')
    live=set(read)
    for i in reversed(range(len(ops))):
        guard(n+i in live,'dead')
        live.update(ops[i][:2])
    guard(set(range(n))<=live,'unused')
    def run(row):
        regs=list(row)
        for i,j,a,b in ops:
            regs.append(a*regs[i]+b*regs[j])
        return [regs[z] for z in read]
    return run

def unit(n,i):
    row=[0]*n
    row[i]=1
    return row

def program(s):
    shape(s)
    guard(set(s)=={'m','k','n','rank','field','pre_A','pre_B','post_C','provenance'},'program keys')
    cnt=[len(s[t]['instructions']) for t in ('pre_A','pre_B','post_C')]
    a=compile_stage(s['pre_A'],'a',25,93)
    b=compile_stage(s['pre_B'],'b',25,93)
    c=compile_stage(s['post_C'],'p',93,25)
    ax=[a(unit(25,i)) for i in range(25)]
    bx=[b(unit(25,i)) for i in range(25)]
    for i,j in product(range(25),repeat=2):
        want=[0]*25
        if i%5==j//5:want[5*(i//5)+j%5]=1
        got=c([x*y for x,y in zip(ax[i],bx[j])])
        guard(got==want,'matrix')
    return cnt,dict(m=5,k=5,n=5,rank=93,field='Z',U=list(map(list,zip(*ax))),V=list(map(list,zip(*bx))),W=[c(unit(93,i)) for i in range(93)])

def tensor(d):
    shape(d)
    guard(set(d)=={'m','k','n','rank','field','U','V','W'},'tensor keys')
    sparse=[]
    for k in 'UVW':
        guard(len(d[k])==93,'rank')
        rows=[]
        for row in d[k]:
            guard(len(row)==25 and all(type(x)==int for x in row) and any(row),'row')
            rows.append([(i,x) for i,x in enumerate(row) if x])
        sparse.append(rows)
    coeff=[0]*(25**3)
    for u,v,w in zip(*sparse):
        for (i,a),(j,b),(k,c) in product(u,v,w):
            coeff[k*625+i*25+j]+=a*b*c
    for r,t,c in product(range(5),repeat=3):
        coeff[(5*r+c)*625+(5*r+t)*25+(5*t+c)]-=1
    guard(not any(coeff),'tensor')
    return dict(equations=len(coeff),naive=sum(len(r)-1 for m in sparse for r in m),
                max_coefficient=max(abs(x) for m in sparse for r in m for _,x in r))

def dyadic(d):
    guard((d['m'],d['k'],d['n'])==(4,4,4),'n4')
    mat=[]
    for k in 'UVW':
        guard(len(d[k])==48,'rank48')
        mat.append([[Fraction(x) for x in row] for row in d[k]])
    guard(all(len(r)==16 and any(r) and all(x.denominator in [1,2,4] for x in r) for m in mat for r in m),'dyadic')
    gamma=max(sum(sum(map(abs,a))*sum(map(abs,b))*abs(c[j]) for a,b,c in zip(*mat)) for j in range(16))
    guard(gamma==120,'dyadic bound')
    return int(gamma)

def controls(s,d,prev,check):
    flags={}
    def reject(name,fn,arg,label):
        try:fn(arg)
        except ValueError as exc:
            guard(str(exc)==label,'unexpected error')
            flags[name]=True
            return
        raise ValueError('accepted '+name)
    for k in 'UVW':
        r=deepcopy(d)
        j=next(i for i,v in enumerate(r[k][0]) if v)
        r[k][0][j]*=-1
        reject('invert_'+k,tensor,r,'tensor')
        guard(not check(r,'Z')[0],'project accepted '+k)
    r=deepcopy(d)
    r['W']=[ [row[5*(i%5)+i//5] for i in range(25)] for row in r['W']]
    reject('transpose_W',tensor,r,'tensor')
    r=deepcopy(d)
    for k in 'UVW':r[k].pop()
    reject('truncate',tensor,r,'rank')
    r=deepcopy(d)
    r['rank']=92
    reject('fake_rank',tensor,r,'shape')
    for k in ('pre_A','pre_B','post_C'):
        r=deepcopy(s)
        a=r[k]['instructions'][0]
        a['s1'],a['s2']=(1,-1) if a['s1']==a['s2'] else (1,1)
        reject('sign_'+k,program,r,'matrix')
    for label,change in [('op',dict(op='scale')),('sign',dict(s1=-1,s2=-1)),('SSA',dict(x1='bad'))]:
        r=deepcopy(s)
        r['pre_A']['instructions'][0].update(change)
        reject(label,program,r,label)
    for label,change in [('alias',dict(coef='-1')),('index',dict(idx=1))]:
        r=deepcopy(s)
        next(x for x in r['post_C']['outputs'] if x['idx']==0).update(change)
        reject(label,program,r,label)
    r=deepcopy(s)
    arr=r['pre_A']['instructions']
    arr.append(dict(arr[0],dst='unused'))
    reject('dead',program,r,'dead')
    r=deepcopy(s)
    arr=r['pre_A']['outputs']
    i=next(i for i,o in enumerate(arr) if o['var']!=arr[0]['var'])
    arr[i]['idx'],arr[0]['idx']=arr[0]['idx'],arr[i]['idx']
    reject('reorder_products',program,r,'matrix')
    reject('fake_count',program,dict(s,total_ops=1),'program keys')
    reject('injected_output',tensor,dict(d,expected_output=[]),'tensor keys')
    r=deepcopy(s)
    r['pre_B']['instructions'][0]['x2']=r['pre_B']['instructions'][-1]['dst']
    reject('forward_read',program,r,'SSA')
    r=deepcopy(s)
    r['post_C']['instructions'][1]['dst']=r['post_C']['instructions'][0]['dst']
    reject('overwrite',program,r,'SSA')
    reject('stale_baseline',improvement,prev,'goal')
    return flags

def improvement(count):
    guard(sum(count)<316,'goal')
