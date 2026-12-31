"""Exact scan on the frozen Fam1 tensor. No Fam2 parameter file is used."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import prod
import json
HERE=Path(__file__).resolve().parent
BASE=HERE.parent/'r06/track_1a_gpu_homotopy_stability/r06_4x4x4_r48_gamma_120_dyadic_lcm4_Q.json'
N=range(4)
E=[[int(i==j) for j in N] for i in N]
def tr(A):
    return list(map(list,zip(*A)))
def mm(A,B):
    return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
def diag(d):
    return [[d[i] if i==j else 0 for j in N] for i in N]
def inv(A):
    m=[list(map(Q,r+e)) for r,e in zip(A,E)]
    for i in N:
        j=next(j for j in range(i,4) if m[j][i])
        m[i],m[j]=m[j],m[i]
        m[i]=[x/m[i][i] for x in m[i]]
        for j in N:
            if i!=j:m[j]=[x-m[j][i]*y for x,y in zip(m[j],m[i])]
    return [r[4:] for r in m]
def load():
    raw=json.loads(BASE.read_text())
    assert 'fam1' in raw['meta']['family'] and raw['meta']['s_exact']=='1/4'
    def mat(v):
        a=[Q(x)*4 for x in v]
        assert all(x.denominator==1 for x in a)
        return [list(map(int,a[i:i+4])) for i in range(0,16,4)]
    return [[mat(x) if k!='W' else tr(mat(x)) for x in raw[k]] for k in 'UVW']
def blocks():
    yield E
    for i,j in combinations(N,2):
        b=[r[:] for r in E]
        b[i][j]=b[j][i]=1
        b[j][j]=-1
        yield b
        if not i:
            k,l=sorted(set(N)-{i,j})
            c=[r[:] for r in b]
            c[k][l]=c[l][k]=1
            c[l][l]=-1
            yield c
    for s in (1,-1):
        yield [[1,1,1,s],[1,1,-1,-s],[1,-1,1,-s],[1,-1,-1,s]]
def frame_scan():
    # The new cyclic factors are Y B Z^-1, Z C X^-1, (X A Y^-1)^T.
    # At first, Y has no diagonal weights. For each output the growth
    # at diagonal weights d is a sum of four terms linear in d divided by d_i.
    coeff=load()
    F=list(blocks())
    def cache(mat):
        rows={}
        for i,a in enumerate(F):
            for j,b in enumerate(F):
                bi=mm(inv(b),diag([4]*4))
                assert all(x.denominator==1 for r in bi for x in r)
                bi=[list(map(int,r)) for r in bi]
                rows[i,j]=[list(map(abs,sum(mm(mm(a,m),bi),[]))) for m in mat]
        return rows
    weights=sorted(set(permutations((100,50,79,100))))
    # Use a coefficient table for every component, compare by cross multiplication.
    scale=16**3
    best=None
    for r in (1,2,0):
        A,B,C=coeff[r],coeff[(r+1)%3],coeff[(r+2)%3]
        U,V,W=cache(A),cache(B),cache(C)
        for y in range(len(F)):
            for z in range(len(F)):
                u=[[sum(t[j:j+4]) for j in range(0,16,4)] for t in U[y,z]]
                for x in range(len(F)):
                    vs=list(map(sum,V[z,x]))
                    M=[[0]*4 for _ in range(16)]
                    for us,v,w in zip(u,vs,W[x,y]):
                        uv=[a*v for a in us]
                        for k,b in enumerate(w):
                            if b:
                                q=M[k]
                                for j in N:q[j]+=b*uv[j]
                    # k is transposed, so k%4 indexes the output row.
                    for d in weights:
                        g=Q(0)
                        for k,(a,b,c,e) in enumerate(M):
                            n=a*d[0]+b*d[1]+c*d[2]+e*d[3]
                            den=d[k%4]*scale
                            if best and n*best[0].denominator>=best[0].numerator*den:break
                            if n*g.denominator>g.numerator*den:g=Q(n,den)
                        else:
                            best=(g,r,x,y,z,d,M)
                            if g<=121:print('probe',*best[:-1],flush=True)
        print('rotation',r,'current best',*best[:-1],flush=True)
        if best[0]<119:break
    g,r,x,y,z,d,M=best
    print('chosen',g,r,x,y,z,d,flush=True)
    spec=dict(rotation=r,X=F[x],Y=F[y],Z=F[z],weights=d,gamma=str(g),K=[[str(Q(t,scale)) for t in row] for row in M])
    (HERE/'work/frame.json').write_text(json.dumps(spec,indent=2)+'\n')
    if g>=120:raise ValueError('insufficient frame')
if __name__=='__main__':frame_scan()
