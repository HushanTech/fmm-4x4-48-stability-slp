"""Bind the selected signed circuits to dense tensors and Lean statements before cold replay."""
import json,sys
from pathlib import Path
from cold import load,program
from cold4 import check
import lean_src,lean4src
from shutil import copyfile
HERE=Path(__file__).resolve().parent
def save(name,d):
    (HERE/name).write_text(json.dumps(d,separators=(',',':'))+'\n')
for f in sys.argv[1:]:
    s=load(HERE/'work'/f)
    stats,t=check(s)
    name=f"{stats['total']}_{stats['residual']}"
    save(f'factored_{name}.json',s)
    save(f'tensor_{name}.json',t)
    (HERE/('Q'+str(stats['total'])+'.lean')).write_text(lean4src.render(s))
if (HERE/'slp_Z.json').exists():
    d=load(HERE/'slp_Z.json')
    c,t=program(d)
    assert sum(c)<335
    save('tensor_Z.json',t)
    (HERE/'Witness.lean').write_text(lean_src.render(d))
