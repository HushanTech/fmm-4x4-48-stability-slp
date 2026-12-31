"""Independent replay of the rank-48 witnesses. No frame search or generator imports."""
from fractions import Fraction as F
from math import lcm,prod
from itertools import permutations,product
from copy import deepcopy
from cold import guard

def rows(d):
    guard(d.get('field')=='Q' and all(type(d.get(k))==int and d[k]==v for k,v in zip(('m','k','n','rank'),(4,4,4,48))),'shape')
    out=[]
    for k in 'UVW':
        guard(len(d[k])==48,'length')
        vals=[]
        for r in d[k]:
            guard(len(r)==16 and all(type(x) in (int,str) for x in r),'format')
            line=[F(x) for x in r]
            guard(any(line),'zero factor')
            guard(all(not x.denominator&(x.denominator-1) for x in line),'odd denominator')
            vals.append(line)
        out.append(vals)
    return out

def exact(d,base=False):
    if not base:guard(set(d)==set(('m','k','n','rank','field','U','V','W')),'keys')
    u,v,w=rows(d)
    n=lcm(*(x.denominator for a in (u,v,w) for r in a for x in r))
    # Evaluate on all pairs of matrix units using only integers.
    a,b,c=([[int(x*n) for x in r] for r in t] for t in (u,v,w))
    for i,j in product(range(16),repeat=2):
        got=[0]*16
        for l,r,t in zip(a,b,c):
            p=l[i]*r[j]
            if p:
                for k,m in enumerate(t):got[k]+=p*m
        want=[0]*16
        if i%4==j//4:want[(i//4)*4+j%4]=n**3
        guard(got==want,'matrix')
    # Direct unscaled rational evaluation, no norms cached by the search.
    vals=[F(0)]*16
    for x,y,z in zip(u,v,w):
        mass=sum(abs(c) for c in x)*sum(abs(c) for c in y)
        for i in range(16):vals[i]+=abs(z[i])*mass
    g=max(vals)
    guard(g==120 if base else g<120,'threshold')
    return dict(gamma=str(g),per_output=list(map(str,vals)),max_positions=[i for i,x in enumerate(vals) if x==g],
                saving=str(120-g),den=n,exponent=n.bit_length()-1,rank=48,matrix_unit_pairs=256,equations=4096,
                nnz=[sum(x!=0 for r in t for x in r) for t in (u,v,w)],
                max_abs_numerator=max(abs(x.numerator) for t in (u,v,w) for r in t for x in r))

def det(A):
    return sum((-1)**sum(p[j]<p[i] for i in range(4) for j in range(i+1,4))*
               prod(A[i][p[i]] for i in range(4)) for p in permutations(range(4)))

def dot(A,B):
    return [[sum(A[i][k]*B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]

def basis(d,cert,base,stat):
    guard(set(cert)==set('XYZM')|{'rotation','powers','gamma','den'},'basis format')
    guard(cert['gamma']==stat['gamma'] and cert['den']==stat['den'],'claimed stats')
    guard('fam1' in base['meta']['family'] and base['meta']['s_exact']=='1/4','source')
    X,Y,Z,M=([[F(x) for x in line] for line in cert[k]] for k in 'XYZM')
    for t in [X,Y,Z,M]:
        guard(len(t)==4 and all(len(line)==4 for line in t),'basis width')
        guard(all(not x.denominator&(x.denominator-1) for line in t for x in line),'basis dyadic')
        z=abs(det(t))
        guard(z>0 and not z.numerator&(z.numerator-1),'dyadic inverse')
    guard(det(M)==1 and any(sum(x!=0 for x in line)>1 for line in M),'mixing')
    T=[dot(M,Y),Z,X]
    guard(any(sum(x!=0 for x in line)>1 for line in T[0]),'actual mixing')
    def matrix(v,side):
        return [[v[j*4+i if side==2 else i*4+j] for j in range(4)] for i in range(4)]
    p=cert['rotation']
    guard(type(p)==int and 0<=p<3,'rotation')
    old=rows(base)
    now=rows(d)
    guard(len(cert['powers'])==48,'scales')
    for i,exps in enumerate(cert['powers']):
        guard(len(exps)==3 and all(type(x)==int and abs(x)<4096 for x in exps) and sum(exps)==0,'scale product')
        for j in range(3):
            f=(p+j)%3
            lhs=dot(matrix(now[j][i],j),T[(j+1)%3])
            rhs=dot(T[j],matrix(old[f][i],f))
            guard(all(a==b*F(2)**exps[j] for l,r in zip(lhs,rhs) for a,b in zip(l,r)),'basis relation')
    return dict(source='r06 Fam1 s=1/4',rotation=p,determinants=list(map(str,map(det,T))),
                det_M='1',non_diagonal=True,term_identities=144,power_products=48)

def controls(d,cert,base,stats,verify):
    flags={}
    def reject(tag,label,fn,*args):
        try:fn(*args)
        except ValueError as e:
            guard(str(e)==label,'unexpected rejection '+tag+' '+str(e))
            flags[tag]=True
        else:raise ValueError('mutation accepted '+tag)
    for k in 'UVW':
        m=deepcopy(d)
        i=next(i for i,v in enumerate(m[k][0]) if F(v))
        m[k][0][i]=str(-F(m[k][0][i]))
        reject('sign_'+k,'matrix',exact,m)
        guard(not verify(m,'Q')[0],'root accepted sign')
    m=deepcopy(d)
    for k in 'UVW':m[k].pop()
    reject('truncate','length',exact,m)
    reject('false_rank','shape',exact,dict(d,rank=47))
    reject('injected_gamma','keys',exact,dict(d,gamma='1'))
    m=deepcopy(d)
    m['W']=[[v[i%4*4+i//4] for i in range(16)] for v in m['W']]
    reject('transpose_W','matrix',exact,m)
    m=deepcopy(d)
    m['V'][0],m['V'][1]=m['V'][1],m['V'][0]
    reject('permuted_V','matrix',exact,m)
    # Scale a whole term without changing the tensor, introducing an odd denominator.
    m=deepcopy(d)
    m['U'][0]=[str(F(x)/3) for x in m['U'][0]]
    m['V'][0]=[str(F(x)*3) for x in m['V'][0]]
    if all(F(x).denominator%3 for x in m['U'][0]):
        m['U'][0]=[str(F(x)/3**100) for x in d['U'][0]]
        m['V'][0]=[str(F(x)*3**100) for x in d['V'][0]]
    guard(verify(m,'Q')[0],'rescaled reference')
    reject('valid_but_non_dyadic','odd denominator',exact,m)
    reject('old_gamma','threshold',exact,{k:base[k] for k in d})
    def fail(name,label,o):reject(name,label,basis,d,o,base,stats)
    fail('false_gamma','claimed stats',dict(cert,gamma='117'))
    fail('false_den','claimed stats',dict(cert,den=cert['den']*2))
    c=deepcopy(cert)
    c['powers'][0][0]+=1
    fail('unbalanced','scale product',c)
    c['powers'][0][1]-=1
    fail('false_scales','basis relation',c)
    fail('wrong_rotation','basis relation',dict(cert,rotation=(cert['rotation']+1)%3))
    c=deepcopy(cert)
    c['X'][1]=c['X'][0]
    fail('singular','dyadic inverse',c)
    c=deepcopy(cert)
    c['M']=[[int(i==j) for j in range(4)] for i in range(4)]
    fail('erase_mixing','mixing',c)
    return flags
