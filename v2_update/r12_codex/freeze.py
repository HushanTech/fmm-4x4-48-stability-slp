"""Metadata for the root and all prior rounds. Prune excluded subtrees before descending."""
import os,json
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
FROZEN=HERE/'lead_audit/inputs.json'

def snapshot():
    files=[p for p in ROOT.iterdir() if not p.name.startswith('.') and not p.is_symlink() and p.is_file()]
    for d in [f'r{i:02d}' for i in range(1,7)]+['r07_pi','r08_pi','r09_codex','r10_codex','r11_codex']:
        for path,dirs,names in os.walk(ROOT/d):
            dirs[:]=[x for x in dirs if x not in {'reusable_assets','.git'} and not x.startswith('.env')]
            files.extend(Path(path)/n for n in names if not n.startswith('.env'))
    return {p.relative_to(ROOT).as_posix():[s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_ino]
            for p in sorted(files) for s in [p.lstat()]}

def compare():
    before=json.loads(FROZEN.read_text())
    now=snapshot()
    if now!=before:
        raise ValueError('protected input changed '+repr([k for k in before.keys()|now.keys() if before.get(k)!=now.get(k)][:6]))
    return len(now)

if __name__=='__main__':
    if not FROZEN.exists():
        with FROZEN.open('x') as f:json.dump(snapshot(),f,indent=1)
    print(compare(),'protected files')
