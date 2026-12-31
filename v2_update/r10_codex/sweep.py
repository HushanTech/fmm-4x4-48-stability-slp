"""Strengthen the two-stage reachability problem with static order and support constraints."""
from cut import *
from flowcut import wmap
class Ranked(Problem):
    def __init__(self,target,pool,total,limit):
        super().__init__(target,pool,18,total,limit)
        s=self.s;v=self.P.id
        for c in CardEnc.atleast(self.cut,bound=16,vpool=self.P,encoding=EncType.seqcounter).clauses:s.add_clause(c)
        V,E=self.V,self.E
        n=len(V)
        # If a functional vanishes on every interface vector, its value vanishes on all targets.
        for j in range(16):
            s.add_clause([self.cut[i] for i,r in enumerate(V) if r[j]])
            for k in range(j):
                for sig in (-1,1):s.add_clause([self.cut[i] for i,r in enumerate(V) if r[j]+sig*r[k]])
        # Strict ordering for every selected operand: threshold h means depth >= h.
        for t,nodes in enumerate(self.nodes):
            H=22 if not t else 30
            depth=[[v(('order',t,i,j)) for j in range(H)] for i in range(n)]
            for i,z in enumerate(nodes):
                q=depth[i]
                s.add_clause([-q[0],z])
                if t:s.add_clause([-self.cut[i],-q[0]])
                elif i in E:s.add_clause([-q[0]]);continue
                for j in range(1,H):s.add_clause([-q[j],q[j-1]])
                opts=[-z]+([self.cut[i]] if t else [])
                for e in self.edges[i]:
                    w=v(('use',t,i,e));opts.append(w)
                    s.add_clause([-w,self.gates[t][e]])
                    s.add_clause([-w,q[0]])
                    for k in e:
                        for j in range(H-1):s.add_clause([-w,-depth[k][j],q[j+1]])
                        s.add_clause([-w,-depth[k][-1]])
                s.add_clause(opts)
        # Mandatory nodes follow from ordinary one-phase closure.
        T={V.index(canon(y)) for y in target}
        for skip in set(range(n))-E-T:
            h=set(E)
            while True:
                sz=len(h)
                for i in range(n):
                    if i!=skip and i not in h and any(all(j in h for j in e) for e in self.edges[i]):h.add(i)
                if sz==len(h):break
            if not T<=h:s.add_clause([self.nodes[0][skip],self.nodes[1][skip]])

def solve(label,k,pool,total,limit,budget):
    t,_=stages(label,k)
    p=Ranked(t,pool,total,limit)
    ans=p.solve(budget);p.close()
    if isinstance(ans,str):
        print(label,k,len(pool),total,limit,ans,flush=True)
        return None
    a,h,b=ans;cost=(len(a)-16,len(b)-16)
    print(label,k,len(pool),total,limit,'found',cost,flush=True)
    f=HERE/'work'/f'cut_{label}_{k}_{sum(cost)}_{cost[1]}.json'
    f.write_text(json.dumps([t,a,h,b]))
    return cost[1]

def mergeW(label):
    t,p=stages(label,2,6)
    t0,p0=stages('204f',2,3)
    perm,sg,mv=wmap(t0,t)
    return p|{canon(tuple(row[j]*s for j,s in zip(perm,sg))) for row in p0}
def run():
    for nm in ['201-balanced','201','202']:
        for k in [0,1]:
            t,p=stages(nm,k)
            tot=len(p)-16
            for extra in [1,0]:
                lo,hi=43,tot+extra
                while hi-lo>1:
                    m=(lo+hi)//2
                    r=solve(nm,k,p,tot+extra,m,.85)
                    if r is None:lo=m
                    else:hi=r
        if nm=='201-balanced':
            for size in [1,4]:
                _,pool=stages(nm,2,size)
                for lim in [48,49,51,53,55,56]:
                    if solve(nm,2,pool,57,lim,1.0):break
            pool=mergeW(nm)
            for lim in [48,49,51,53,55,56]:
                if solve(nm,2,pool,57,lim,1.6):break
if __name__=='__main__':run()
