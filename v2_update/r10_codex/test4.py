from pathlib import Path
from cold import load
from cold4 import check,controls4,tensor4
import lean4src
import sys,json
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
import verify
base=load(here.parent/'r06/track_2_slp_frontier/r06_4x4x4_r48_Q_d16_factored_slp.json')
for path in sorted((here/'work').glob('best_*.json')):
    d=load(path)
    s,t=check(d)
    print(path.name,s,tensor4(t),flush=True)
    print(len(controls4(d,t,base,verify.verify_decomposition)),'controls',flush=True)
    (here/'work'/'Draft.lean').write_text(lean4src.render(d))
