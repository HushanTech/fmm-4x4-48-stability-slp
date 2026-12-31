"""Map several PLinOpt output DAGs into the coordinates of the 201 scheme."""
from pathlib import Path
import os,json,sys,random
HERE=Path(__file__).resolve().parent
PREV=HERE.parent/'r10_codex'
sys.path.insert(0,str(PREV))
from flowcut import stages,canon,units,transpose,std,wmap,stages_for,sign,vf
sys.path.pop(0)

def init():
    dst,_=stages('201',2)
    targets=set(map(canon,dst))
    pools=set()
    for label in ['201','201-balanced','203','202','204f']:
        source,pool=stages(label,2)
        perm,sg,_=wmap(source,dst)
        for r in range(16 if label!='204f' else 1):
            if label!='204f':
                d=json.loads((std/f'4x4x4_48_{label}_slp.json').read_text())
                pool=set(units)
                transpose(d['post_C'],units,pool,random.Random(r),'p',48)
            nodes={canon(tuple(v[j]*s for j,s in zip(perm,sg))) for v in pool}
            assert targets|set(units)<=nodes
            order=units+sorted(targets-set(units))+sorted(nodes-targets-set(units))
            assert len(order)==len(nodes)
            if all(x%2==0 and abs(x)<=6 for v in order for x in v):pools.add(tuple(order))
    assert pools
    print('W pools',len(pools),sorted(set(map(len,pools))),flush=True)
    with (HERE/'work/w.in').open('w') as f:
        print(len(pools),file=f)
        for pool in sorted(pools):
            print(len(pool),file=f)
            for row in list(pool)+dst:
                print(*(x//2 for x in row),file=f)
def build(path):
    from cold4 import check
    from lean4src import render
    seq=iter(map(int,path.read_text().split()))
    def rows():
        return [[2*next(seq) for _ in range(16)] for i in range(next(seq))]
    t,_=stages('201',2)
    a,h,b=rows(),rows(),rows()
    assert next(seq,None) is None and len(h)==16 and len(a)>16
    cut=HERE/'work/cutW.json'
    cut.write_text(json.dumps([t,a,h,b]))
    d=dict(field='Q',m=4,k=4,n=4,rank=48,d_A=16,d_B=16,d_C=16,provenance='r11_codex, PLinOpt 201 with three nontrivial cuts')
    for k,p in enumerate([PREV/'work/cut_201_0_55_50.json',PREV/'work/cut_201_1_57_50.json',cut]):
        phi,rem=stages_for('201',k,p)
        d['Phi_'+'ABC'[k]]=phi
        d[['U_tilde','V_tilde','Wt_tilde'][k]]=rem
    sign(d)
    ok,msg,stats=vf.verify_factored_slp_data(d,'Q')
    assert ok,msg
    r,ten=check(d)
    assert stats['total_one_level_ops']==r['total']<202
    print('factored',r['total'],r['residual'],r['stage_ops'],flush=True)
    for k,value in [('factored',d),('tensor',ten)]:
        (HERE/f"{k}_{r['total']}_{r['residual']}.json").write_text(json.dumps(value,separators=(',',':'))+'\n')
    (HERE/f"Q{r['total']}.lean").write_text(render(d))
if __name__=='__main__':
    if sys.argv[1]=='init':init()
    else:
        best=None
        for path in sorted((HERE/'work').glob('w4*.out')):
            if path.stat().st_size:
                n=int(path.read_text().split()[0])
                if best is None or best[0]<n:best=(n,path)
        if best:build(best[1])
        else:print('no new 4x4 witness')
