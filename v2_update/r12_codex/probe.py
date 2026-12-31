"""Run the first identity and the bound early, before the full kernel replay."""
from pathlib import Path
from checklean import BIN
from lean_gamma import render
import json,subprocess,os,sys,tempfile
here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(dir=here/'work') as x:
    src=render(json.loads((here/'dyadic.json').read_text()))
    part=src.split('theorem entry1 ')[0]+'def growth'+src.split('def growth')[1].replace('#print axioms correct','#print axioms entry0')
    (Path(x)/'Test.lean').write_text(part)
    cpu=min(os.sched_getaffinity(0))
    res=subprocess.run(['taskset','-c',str(cpu),str(BIN/'lean'),'-j1','-s32768','Test.lean'],cwd=x,timeout=90)
    sys.exit(res.returncode)
