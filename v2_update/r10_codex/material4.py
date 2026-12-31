"""Build a strict signed six-stage circuit from three sets of reachable nodes."""
from cut import *
from copy import deepcopy
from itertools import product
sys.path[:0]=[str(ROOT/p) for p in ['r01/track_d_sat_cse','r02/track_c_lp_postcse','r05/track_2b_slp_frontier']]
import verify_factored_slp as vf
from reconstruct_w8 import synth_fwd,t_transpose

def sign(d):
    ids=IDPool()
    C=[]
    def forbid(lst,fun):
        for z in product([0,1],repeat=len(lst)):
            if not fun(*z):C.append([x if bit==0 else -x for x,bit in zip(lst,z)])
    for p in 'ab':
        for j in range(16):C.append([-ids.id(f'{p}_{j}')])
    out={}
    for name in ['Phi_A','Phi_B','U_tilde','V_tilde','Wt_tilde','Phi_C']:
        for a in d[name]['instructions']:
            x=ids.id(a['dst'])
            if a['op']=='add':
                forbid([x,ids.id(a['x1']),ids.id(a['x2'])],lambda x,y,z: (x^y)==(a['s1']<0) or (x^z)==(a['s2']<0))
            else:forbid([x,ids.id(a['x'])],lambda x,y:x==y)
        out[name]=[]
        for o in sorted(d[name]['outputs'],key=lambda a:a['idx']):
            x=ids.id(o['var']);sgn=int(o['coef'])<0
            link={'Phi_A':'ea','Phi_B':'eb','Wt_tilde':'ec'}
            if name in link:forbid([x,ids.id(f"{link[name]}_{o['idx']}")],lambda a,b:(a^b)==sgn)
            elif name=='Phi_C':C.append([x if sgn else -x])
            else:out[name].append((x,sgn))
    for i,((x,s),(y,t)) in enumerate(zip(out['U_tilde'],out['V_tilde'])):
        forbid([x,y,ids.id(f'p_{i}')],lambda a,b,c:(a^b^c)==(s^t))
    with Glucose3(bootstrap_with=C) as solver:
        if not solver.solve():raise ValueError('unsigned')
        model=set(solver.get_model())
    flag=lambda x:ids.id(x) in model
    for item in d.values():
        if not isinstance(item,dict):continue
        for a in item['instructions']:
            if a['op']=='add':
                for j in '12':
                    if flag(a['dst'])!=flag(a['x'+j]):a['s'+j]*=-1
                assert max(a['s1'],a['s2'])==1
        for o in item['outputs']:o['coef']='1'
    return d

def construct(paths,orig):
    doc=dict(field='Q',m=4,k=4,n=4,rank=48,d_A=16,d_B=16,d_C=16,provenance='r10_codex, 16-dimensional cuts on '+orig)
    for k,path in enumerate(paths):
        p='abc'[k];e='e'+p
        t,a,h,b=[[tuple(v) for v in stage] for stage in json.loads(Path(path).read_text())]
        phi=synth_fwd([(f'{p}_{i}',v) for i,v in enumerate(units)],list(enumerate(h)),a,True,'phi'+p)
        rem=synth_fwd([(f'{e}_{i}',v) for i,v in enumerate(h)],list(enumerate(t)),b,True,'rem'+p)
        if k==2:
            phi=t_transpose(phi,'c',16,16,'ec','phiw')
            rem=t_transpose(rem,'ec',16,48,'p','remw')
        doc['Phi_'+p.upper()]=phi
        doc[['U_tilde','V_tilde','Wt_tilde'][k]]=rem
    sign(doc)
    ok,msg,v=vf.verify_factored_slp_data(doc,'Q')
    assert ok,msg
    print(v['residual_ops'],v['conversion_ops'],v['total_one_level_ops'],v['stage_ops'])
    return doc,v

if __name__=='__main__':
    doc,v=construct(sys.argv[2:],sys.argv[1])
    assert v['total_one_level_ops']<204
    (HERE/f"factored_{v['total_one_level_ops']}_{v['residual_ops']}.json").write_text(json.dumps(doc,separators=(',',':'))+'\n')
