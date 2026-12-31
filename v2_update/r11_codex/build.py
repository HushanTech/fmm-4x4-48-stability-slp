"""Conversion between the signed circuit and a set of three transposed pool problems."""
import json,sys,subprocess
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path[:0]=[str(ROOT/'r07_pi'),str(ROOT/'r01/track_d_sat_cse')]
from slp_core import extract,cost,canon,materialize
from sign_cnf import encode,check_model,apply
import verify_slp

def raw(data):
    return ''.join(str(len(h))+'\n'+''.join(' '.join(map(str,z))+'\n' for z in t+h) for t,h in data)

def read(block):
    src=iter(block.strip().splitlines())
    count=int(next(src))
    g=[]
    for i in range(3):
        h,ops=map(int,next(src).split())
        vectors=[tuple(map(int,next(src).split())) for _ in range(h+93)]
        assert all(len(row)==25 for row in vectors)
        g.append((vectors[:93],vectors[93:]))
        assert cost(g)[i]==ops
    assert sum(cost(g))+68==count
    return count,g

def emit(g,goal,dst,origin):
    from pysat.solvers import Glucose3
    for seed in range(48):
        doc=materialize(g,seed)
        ids,cnf=encode(doc)
        with Glucose3(bootstrap_with=cnf) as s:
            if not s.solve():continue
            bits=[v>0 for v in s.get_model()]
        assert check_model(cnf,bits)
        doc=apply(doc,ids,bits)
        ok,msg,v=verify_slp.verify_slp_data(doc,'Z')
        assert ok and v['total_ops_with_negations']==goal==v['pure_additions'] and not v['both_neg_adds'],msg
        doc['provenance']=f'r11_codex, unimodular basis and signed tensor moves, graph {origin}, SAT materialization seed {seed}'
        dst.write_text(json.dumps(doc,separators=(',',':'))+'\n')
        print('SIGNED',goal,cost(g),seed,dst.name,flush=True)
        return True
    return False
if __name__=='__main__':
    if sys.argv[1]=='init':
        g=extract(json.loads((ROOT/'r10_codex/slp_Z.json').read_text()))
        assert cost(g)==[80,83,85]
        (HERE/'work/start').write_text(raw(g))
    else:
        files=[Path(s) for s in sys.argv[1:]]
        candidates=[(*read(z),p.name) for p in files for z in p.read_text().split('NEW ')[1:]]
        for goal,g,origin in sorted(candidates,key=lambda x:x[0]):
            if goal>=316:break
            print('candidate',goal,flush=True)
            if emit(g,goal,HERE/'slp_Z.json',origin):
                (HERE/'work/best').write_text(raw(g))
                sys.exit(0)
        sys.exit('no signed improvement')
