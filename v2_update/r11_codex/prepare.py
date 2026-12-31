"""Emit the tensor by forward symbolic execution of the signed circuit, before cold audit."""
import json,sys
from pathlib import Path
import lean_src
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'r01/track_d_sat_cse'))
import verify_slp

def publish():
    s=json.loads((here/'slp_Z.json').read_text())
    d=dict(m=5,k=5,n=5,rank=93,field='Z')
    for k,name,ip,op,n,m in [('U','pre_A','a','u',25,93),('V','pre_B','b','v',25,93),('W','post_C','p','c',93,25)]:
        instr,outs=verify_slp.normalize_stage(s[name],name,None,op,m)
        M,_=verify_slp.execute_stage(instr,outs,ip,n,m,'Z',name)
        if k=='W':M=list(zip(*M))
        assert all(int(x)==x for row in M for x in row)
        d[k]=[list(map(int,row)) for row in M]
    (here/'tensor_Z.json').write_text(json.dumps(d,separators=(',',':'))+'\n')
    (here/'Witness.lean').write_text(lean_src.render(s))

if __name__=='__main__':publish()
