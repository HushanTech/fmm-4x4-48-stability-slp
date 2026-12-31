"""Independent scalar interpreter. No graph synthesis or SAT code."""
from fractions import Fraction as F
from itertools import product
from copy import deepcopy
from cold import guard,unit
from math import lcm
stages=['Phi_A','U_tilde','Phi_B','V_tilde','Wt_tilde','Phi_C']

def determinant(rows):
    a=[list(map(F,row)) for row in rows]
    d=F(1)
    for j in range(16):
        k=next((i for i in range(j,16) if a[i][j]),None)
        guard(k is not None,'singular')
        if k!=j:
            a[j],a[k]=a[k],a[j]
            d=-d
        d*=a[j][j]
        for i in range(j+1,16):
            c=a[i][j]/a[j][j]
            a[i]=[x-c*y for x,y in zip(a[i],a[j])]
    return d

def stage(st,p,n,m):
    guard(set(st)=={'instructions','outputs'},'format')
    v={f'{p}_{i}':i for i in range(n)}
    ops=[];scales=0
    for a in st['instructions']:
        d=a['dst']
        guard(type(d)==str and d and d not in v,'SSA')
        if a['op']=='scale':
            guard(set(a)=={'op','dst','x','coef'} and a['x'] in v and a['coef']=='1/2','scale')
            scales+=1
            ops.append(((v[a['x']],F(1,2)),))
        else:
            guard(a['op']=='add' and set(a)=={'op','dst','x1','x2','s1','s2'},'op')
            guard(a['x1'] in v and a['x2'] in v,'SSA')
            guard(type(a['s1'])==type(a['s2'])==int and (a['s1'],a['s2']) in ((1,1),(-1,1),(1,-1)),'sign')
            ops.append(((v[a['x1']],a['s1']),(v[a['x2']],a['s2'])))
        v[d]=len(v)
    read=[None]*m
    for x in st['outputs']:
        guard(set(x)=={'var','idx','coef'} and x['coef']=='1','alias')
        i=x['idx']
        guard(type(i)==int and 0<=i<m and read[i] is None and x['var'] in v,'index')
        read[i]=v[x['var']]
    guard(None not in read,'index')
    need=set(read)
    for i in reversed(range(len(ops))):
        guard(n+i in need,'dead')
        need.update(j for j,w in ops[i])
    guard(set(range(n))<=need,'unused')
    def run(x):
        r=list(x)
        for op in ops:r.append(sum(r[j]*s for j,s in op))
        return [r[i] for i in read]
    return run,len(ops),scales

def check(s,baseline=False):
    guard(all(type(s[k])==int and s[k]==v for k,v in zip(('m','k','n','rank','d_A','d_B','d_C'),(4,4,4,48,16,16,16))) and s['field']=='Q','shape')
    f,cost,scales=zip(*(stage(s[k],p,n,m) for k,p,n,m in zip(stages,['a','ea','b','eb','p','ec'],[16,16,16,16,48,16],[16,48,16,48,16,16])))
    guard(all(cost[i]>0 for i in [0,2,5]),'empty conversion')
    res=cost[1]+cost[3]+cost[4]
    conv=cost[0]+cost[2]+cost[5]
    if baseline:guard((res,conv) in {(168,36),(174,28)},'baseline')
    else:guard(res+conv<202 or res<168,'goal')
    det=[str(determinant([f[j](unit(16,i)) for i in range(16)])) for j in (0,2,5)]
    au=[f[1](f[0](unit(16,i))) for i in range(16)]
    bv=[f[3](f[2](unit(16,i))) for i in range(16)]
    w=[f[5](f[4](unit(48,i))) for i in range(48)]
    for i,j in product(range(16),repeat=2):
        expect=[0]*16
        if i%4==j//4:expect[i//4*4+j%4]=1
        guard(f[5](f[4]([x*y for x,y in zip(au[i],bv[j])]))==expect,'matrix')
    data=dict(m=4,k=4,n=4,rank=48,field='Q',U=list(zip(*au)),V=list(zip(*bv)),W=w)
    for k in 'UVW':data[k]=[list(map(str,row)) for row in data[k]]
    return dict(residual=res,conversion=conv,total=res+conv,stage_ops=dict(zip(stages,cost)),leading_constant=str(1+F(res,32)),
                determinants=det,matrix_unit_pairs=256,shifts=sum(scales),additions=sum(cost)-sum(scales),unary=0,both_negative=0),data

def tensor4(d):
    guard(d['field']=='Q' and (d['m'],d['k'],d['n'],d['rank'])==(4,4,4,48),'shape')
    M=[[[F(x) for x in r] for r in d[k]] for k in 'UVW']
    guard(all(len(m)==48 and all(len(v)==16 and any(v) for v in m) for m in M),'rank')
    den=lcm(*(x.denominator for m in M for r in m for x in r))
    guard(den&(den-1)==0,'non-dyadic')
    M=[[[(j,int(den*x)) for j,x in enumerate(r) if x] for r in m] for m in M]
    coeff=[0]*4096
    for a,b,c in zip(*M):
        for (i,x),(j,y),(k,z) in product(a,b,c):coeff[i*256+j*16+k]+=x*y*z
    for i,j,k in product(range(4),repeat=3):coeff[(i*4+j)*256+(j*4+k)*16+i*4+k]-=den**3
    guard(not any(coeff),'tensor')
    return dict(equations=4096,denominator=den)

def controls4(s,d,ref,root):
    result={}
    def reject(name,f,z,errors):
        try:f(z)
        except ValueError as exc:
            guard(str(exc) in errors,'unexpected error')
            result[name]=True
            return
        raise ValueError('undetected '+name)
    for k in 'UVW':
        v=deepcopy(d)
        i=next(i for i,x in enumerate(v[k][0]) if F(x))
        v[k][0][i]=str(-F(v[k][0][i]))
        reject('invert_'+k,tensor4,v,['tensor'])
        guard(not root(v,'Q')[0],'project accepted sign')
    v=deepcopy(d)
    for k in 'UVW':v[k].pop()
    reject('truncate',tensor4,v,['rank'])
    for k in stages:
        v=deepcopy(s)
        a=next(a for a in v[k]['instructions'] if a['op']=='add')
        a['s1'],a['s2']=(1,-1) if a['s1']==a['s2'] else (1,1)
        reject('invert_'+k,check,v,['singular','matrix'])
    v=deepcopy(s)
    next(x for k in stages for x in v[k]['instructions'] if x['op']=='scale')['coef']='1/3'
    reject('scale',check,v,['scale'])
    for field,change in [('shape',{'d_A':17}),('rank',{'rank':47})]:
        v=deepcopy(s);v.update(change)
        reject(field,check,v,['shape'])
    for msg,change in [('op',dict(op='move')),('SSA',dict(x1='bad')),('sign',dict(s1=-1,s2=-1))]:
        v=deepcopy(s);next(a for a in v['Wt_tilde']['instructions'] if a['op']=='add').update(change)
        reject(msg,check,v,[msg])
    for msg,change in [('alias',dict(coef='-1')),('index',dict(idx=16))]:
        v=deepcopy(s);v['Phi_C']['outputs'][0].update(change)
        reject(msg,check,v,[msg])
    v=deepcopy(s)
    o=v['U_tilde']['outputs'];o[0]['idx'],o[1]['idx']=o[1]['idx'],o[0]['idx']
    reject('product_order',check,v,['matrix'])
    reject('stale_baseline',check,ref,['goal'])
    return result
