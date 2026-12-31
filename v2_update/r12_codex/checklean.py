"""Fresh compilation, theorem-source binding, kernel replay and one genuinely false identity."""
import os,re,subprocess
from tempfile import TemporaryDirectory
from pathlib import Path
from cold import guard
from lean_src import render as intsrc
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
                   cwd=wd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=280,
                   env=dict({k:v for k,v in os.environ.items() if k!="LEAN_NUM_THREADS"},PATH=str(BIN)+os.pathsep+os.environ['PATH'],LEAN_PATH=str(wd),MALLOC_ARENA_MAX='1'))
            if negative:
                markers=('grind','unsolved goals') if negative=='rhs' else ('decide','false')
                if not (p.returncode==1 and 'error:' in p.stdout and any(k in p.stdout for k in markers)
                        and 'timeout' not in p.stdout):
                    raise ValueError('negative Lean '+negative+' exit '+str(p.returncode)+' '+p.stdout[:350])
            elif p.returncode or 'warning:' in p.stdout or 'sorryAx' in p.stdout:
                (HERE/'work'/(mod+'-error.log')).write_text(p.stdout)
                raise RuntimeError(p.stdout[:400])
            return p.stdout.strip()
        guard('version 4.36.0,' in run('lean','--version'),'version')
        (wd/(mod+'.lean')).write_text(src)
        out=run('lean','-o',mod+'.olean',mod+'.lean')
        guard(out.startswith("'"+ns+".correct' "),'theorem')
        has_bound=mod in ('Compact','Dyadic')
        if has_bound:guard("'"+ns+".bound' does not depend on any axioms" in out,'gamma theorem')
        ax=sorted({s.strip() for xs in re.findall(r'axioms: \[([^]]*)\]',out) for s in xs.split(',')})
        guard(set(ax)<={'propext','Quot.sound','Classical.choice'},'axioms')
        replay=run('leanchecker','-v',mod)
        guard('replaying '+mod in replay,'replay')
        lhs,rhs=src.split('theorem entry1 ')[0].rsplit('\ndef ',1)
        bad=lhs+'\ndef '+rhs.replace('a 0 * b 0','a 0 * b 1',1)
        guard('a 0 * b 0' in src and bad!=src.split('theorem entry1 ')[0],'no mutation')
        if has_bound:
            # A counterexample refutes the altered identity. Avoid asking
            # nonlinear proof search to exhaust a false universal theorem.
            e00='def e00 (i : Nat) : Int := if i = 0 then 1 else 0\n'
            claim='theorem altered : (evaluate (fun x => x) e00 e00).c0 = (target e00 e00).c0 := by decide +kernel\n'
            bad=bad.split('theorem entry0 ')[0]+e00+claim
        (wd/'Bad.lean').write_text(bad+'end '+ns+'\n')
        run('lean','Bad.lean',negative=('unit' if has_bound else 'rhs'))
        extra={}
        if has_bound:
            prefix=src.split('theorem entry0 ')[0]
            section=src[src.index('def growth') : src.index('theorem bound')]
            (wd/'WrongBound.lean').write_text(prefix+section+'theorem falseGrowth : peak growth < 100 * D * D * D := by decide +kernel\nend '+ns+'\n')
            run('lean','WrongBound.lean',negative='bound')
            extra=dict(bound=ns+'.bound',bound_axioms=[],wrong_bound_rejected=True,rhs_counterexample='E00 * E00')
        return dict(version='4.36.0',module=mod,theorem=ns+'.correct',imports=['Init'],axioms=ax,threads=1,
                    entries=d['m']**2,source_bound=True,leanchecker=True,command='leanchecker -j1 -s32768 -v '+mod,affinity_cpus=1,wrong_rhs_rejected=True,sorry=0,native_decide=0,**extra)
