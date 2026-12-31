"""Fresh compilation, theorem-source binding, kernel replay and one genuinely false identity."""
import os,re,subprocess
from tempfile import TemporaryDirectory
from pathlib import Path
from cold import guard
from lean_src import render as intsrc
from lean4src import render as dyadsrc
HERE=Path(__file__).resolve().parent
BIN=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin'

def verify(d,mod,render,ns,idx=0):
    cpus=sorted(os.sched_getaffinity(0))
    cpu=cpus[idx%len(cpus)]
    src=(HERE/(mod+'.lean')).read_text()
    guard(src==render(d),'Lean source does not match circuit')
    guard(re.findall(r'^import .*',src,re.M)==['import Init'],'imports')
    guard(not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b',src),'trust')
    with TemporaryDirectory(dir=HERE/'work') as path:
        wd=Path(path)
        def run(bin,*args,negative=False):
            p=subprocess.run(['taskset','-c',str(cpu),str(BIN/bin),'-j1','-s32768',*args],
                   cwd=wd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=205,
                   env=dict(os.environ,PATH=str(BIN)+os.pathsep+os.environ['PATH'],LEAN_PATH=str(wd),LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='1'))
            if negative:guard(p.returncode==1 and 'error:' in p.stdout and ('grind' in p.stdout or 'unsolved goals' in p.stdout),'negative Lean')
            elif p.returncode or 'warning:' in p.stdout or 'sorryAx' in p.stdout:
                (HERE/'work'/(mod+'-error.log')).write_text(p.stdout)
                raise RuntimeError(p.stdout[:400])
            return p.stdout.strip()
        guard('version 4.36.0,' in run('lean','--version'),'version')
        (wd/(mod+'.lean')).write_text(src)
        out=run('lean','-o',mod+'.olean',mod+'.lean')
        guard(out.startswith("'"+ns+".correct' "),'theorem')
        ax=[] if 'does not depend on any axioms' in out else re.search(r'axioms: \[([^]]*)\]',out)[1].split(', ')
        guard(set(ax)<={'propext','Quot.sound','Classical.choice'},'axioms')
        replay=run('leanchecker','-v',mod)
        guard('replaying '+mod in replay,'replay')
        lhs,rhs=src.split('theorem entry1 ')[0].rsplit('\ndef ',1)
        bad=lhs+'\ndef '+rhs.replace('a 0 * b 0','a 0 * b 1',1)
        guard('a 0 * b 0' in src and bad!=src.split('theorem entry1 ')[0],'no mutation')
        (wd/'Bad.lean').write_text(bad+'end '+ns+'\n')
        run('lean','Bad.lean',negative=True)
        return dict(version='4.36.0',module=mod,theorem=ns+'.correct',imports=['Init'],axioms=ax,threads=1,
                    entries=d['m']**2,source_bound=True,leanchecker=True,command='leanchecker -j1 -s32768 -v '+mod,affinity_cpus=1,wrong_rhs_rejected=True,sorry=0,native_decide=0)
