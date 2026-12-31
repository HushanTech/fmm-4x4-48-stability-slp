"""Protect the original inputs, including frozen baselines from all nine rounds."""
import json
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FROZEN = HERE / 'lead_audit' / 'inputs.json'

def snapshot():
    files = [p for p in ROOT.iterdir() if p.is_file() and not p.name.startswith('.')]
    for d in [f'r{i:02d}' for i in range(1,7)] + ['r07_pi','r08_pi','r09_codex']:
        files.extend(p for p in (ROOT/d).rglob('*') if 'reusable_assets' not in p.parts and not p.name.startswith('.env') and p.is_file())
    return {p.relative_to(ROOT).as_posix():[s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_ino]
            for p in sorted(files) for s in [p.stat()]}

def compare():
    before = json.loads(FROZEN.read_text())
    now = snapshot()
    if before != now:
        raise ValueError('protected inputs changed: ' + repr([k for k in before.keys() | now.keys() if before.get(k)!=now.get(k)][:8]))
    return len(now)

if __name__ == '__main__':
    if not FROZEN.exists():
        with FROZEN.open('x') as f:
            json.dump(snapshot(),f,indent=1)
    print(compare(),'protected files')
