"""Move off the diagonal family by using determinant-one dyadic blocks."""
from fractions import Fraction as Q
from math import gcd, lcm, isqrt, prod
from itertools import product
import json
from frame import E,N,mm,tr,diag,inv,load,HERE

def ints(A):
    d=lcm(*(x.denominator for r in A for x in r))
    assert d & (d-1)==0
    return [[int(x*d) for x in r] for r in A],d

def raw(spec):
    factors=load()
    i=spec['rotation']
    x,y,z=[spec[k] for k in ('X','Y','Z')]
    def pair(a,b,j):
        return [mm(mm(a,m),inv(b)) for m in factors[j%3]]
    return pair(y,z,i),pair(z,x,i+1),list(map(tr,pair(x,y,i+2)))

class Score:
    # All contractions are integral after clearing each of the three denominators.
    def __init__(self,spec):
        self.uvw=raw(spec)
        self.base=[]
        for v in self.uvw:
            a,d=ints([sum(m,[]) for m in v])
            self.base.append(([ [r[j:j+4] for j in (0,4,8,12)] for r in a],d*4))
        self.a=[u for u in self.base[0][0]]
        self.b=[sum(map(abs,sum(v,[]))) for v in self.base[1][0]]
        self.w=self.base[2][0]
        self.d=prod(y for _,y in self.base)
    def __call__(self,M):
        P,p=ints(M)
        S,q=ints(tr(inv(M)))
        G=[0]*16
        for A,b,W in zip(self.a,self.b,self.w):
            u=sum(map(abs,sum(mm(P,A),[])))*b
            for j,z in enumerate(sum(mm(S,W),[])):G[j]+=u*abs(z)
        return Q(max(G),p*q*self.d)
    def emit(self,M,tag):
        goal=self(M)
        assert goal<120 and mm(M,inv(M))==E
        doc=dict(m=4,k=4,n=4,rank=48,field='Q',U=[],V=[],W=[])
        def fmt(v):
            return v.numerator if v.denominator==1 else str(v)
        # Redistribute powers of two within each term to minimize its largest denominator.
        powers=[]
        for a,b,w in zip(*self.uvw):
            t=[mm(M,a),b,mm(tr(inv(M)),w)]
            lines=[[Q(x,4) for x in sum(m,[])] for m in t]
            def order(v):
                k=gcd(*(x.numerator for x in v))
                assert k>0
                den=lcm(*(x.denominator for x in v))
                assert den & (den-1)==0
                return (k&-k).bit_length()-den.bit_length()
            es=[order(r) for r in lines]
            low,extra=divmod(sum(es),3)
            ex=[low+int(i<extra)-e for i,e in enumerate(es)]
            assert sum(ex)==0
            powers.append(ex)
            for name,line,k in zip('UVW',lines,ex):
                doc[name].append([fmt(x*Q(2)**k) for x in line])
        den=lcm(*(Q(x).denominator for k in 'UVW' for row in doc[k] for x in row))
        cert=dict(rotation=spec['rotation'],X=spec['X'],Y=spec['Y'],Z=spec['Z'],
                  M=[[fmt(x) for x in r] for r in M],powers=powers,gamma=str(goal),den=den)
        print(tag,'gamma',str(goal),float(goal),'lcm',den,'M',cert['M'],flush=True)
        (HERE/(tag+'.json')).write_text(json.dumps(doc,separators=(',',':'))+'\n')
        (HERE/(tag+'_basis.json')).write_text(json.dumps(cert,indent=1)+'\n')
        return doc

def finer(spec,bits=30):
    # Solve for a positive diagonal target by power iteration. Every quantity
    # used to generate or evaluate the approximation is an integer or fraction.
    K=[list(map(Q,r)) for r in spec['K']]
    assert all(K[k]==K[k%4] for k in range(16))
    v=[1]*4
    for _ in range(30):
        v=[sum(x*y for x,y in zip(r,v)) for r in K[:4]]
    # Divide by the fourth root of the product to obtain determinant one.
    # Only three coordinates need to be independently rounded.
    D=2**bits
    pivot=min(N,key=lambda i:v[i])
    M=E
    for i in N:
        if i==pivot:continue
        t=v[i]**4/prod(v)
        def floor4(x):
            return isqrt(isqrt(x.numerator*D**4//x.denominator))
        a=Q(floor4(t),D)
        b=Q(floor4(1/t),D)
        e=Q(1,2**(bits//2))
        m=[r[:] for r in E]
        m[i][i],m[pivot][pivot],m[i][pivot],m[pivot][i]=a,b,e,(a*b-1)/e
        M=mm(m,M)
    return M

def tridiagonal(spec,score):
    # Along three coordinates solve a*b*c - c*e*f - a*g*h = D^3.
    # Filter by the determinant before paying for a tensor contraction.
    lo,mid,i,j=sorted(N,key=lambda r:spec['weights'][r])
    for power in range(5,11):
        D=1<<power
        limit=max(1,D//55)
        pairs={}
        for e in range(1,limit+1):
            for f in range(-limit,limit+1):
                if not f:continue
                if e*f not in pairs or e+abs(f)<sum(map(abs,pairs[e*f])):
                    pairs[e*f]=e,f
        options=[]
        for a in range(D*122//100,D*130//100+1):
            for c in range(a+1,D*130//100+1):
                b=(D**3+a*c//2)//(a*c)
                if not 59*D<=100*b<=66*D:continue
                delta=a*b*c-D**3
                if abs(delta)>(a+c)*limit*limit:continue
                for x,(e,f) in pairs.items():
                    y,r=divmod(delta-c*x,a)
                    if not r and y in pairs:
                        g,h=pairs[y]
                        options.append((abs(a-c)+e+abs(f)+g+abs(h)+abs(b*2-a),a,b,c,e,f,g,h))
        best=Q(120)
        win=None
        for _,a,b,c,e,f,g,h in sorted(options)[:25]:
            for s,t in product((-1,1),repeat=2):
                M=[r[:] for r in E]
                M[i][i],M[lo][lo],M[j][j]=Q(a,D),Q(b,D),Q(c,D)
                M[i][lo],M[lo][i]=Q(s*e,D),Q(s*f,D)
                M[lo][j],M[j][lo]=Q(t*g,D),Q(t*h,D)
                gamma=score(M)
                if gamma<best:best,win=gamma,M
        if win is not None:
            print('tridiagonal denominator',D,flush=True)
            return win
    return None

def short(spec,score):
    # Two embedded 2x2 blocks. Align an outer pair with the two equal
    # weights, leaving the weight near 0.79 unchanged. Try both signs.
    l,j,i,k=sorted(N,key=lambda r:spec['weights'][r])
    record=Q(120)
    win=None
    for power in range(5,13):
        D=1<<power
        for a in range(124*D//100,128*D//100+1):
            b=(D**2+a//2)//a
            delta=a*b-D*D
            if not delta:continue
            for e in range(1,D//60+1):
                if delta%e or abs(delta//e)>D//60:continue
                for s,t in product((-1,1),repeat=2):
                    M=E
                    for u,sign in ((i,s),(k,t)):
                        m=[r[:] for r in E]
                        m[u][u],m[l][l]=Q(a,D),Q(b,D)
                        m[u][l],m[l][u]=Q(e*sign,D),Q(delta//e*sign,D)
                        M=mm(m,M)
                    g=score(M)
                    if g<record:record,win=g,M
        if win is not None:
            print('short blocks denominator',D,flush=True)
            return win
    return None

if __name__=='__main__':
    spec=json.loads((HERE/'work/frame.json').read_text())
    score=Score(spec)
    M=tridiagonal(spec,score)
    if M is None:M=short(spec,score)
    if M is not None:score.emit(M,'compact')
    score.emit(finer(spec,44),'dyadic')
