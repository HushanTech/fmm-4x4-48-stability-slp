"""Translate an SSA program verbatim to Init. The right hand side uses row-major multiplication."""
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
def render(slp):
    out=['import Init','namespace R11','set_option maxHeartbeats 4000000','set_option maxRecDepth 8192','structure Mat where']
    out += [f'  c{i} : Int' for i in range(25)]
    out += ['','def circuit (a b : Nat → Int) : Mat :=']
    table={f'{s}_{j}':f'{s} {j}' for s in ('a','b') for j in range(25)}
    def stage(name):
        for op in slp[name]['instructions']:
            a,b=table[op['x1']],table[op['x2']]
            s,t=op['s1'],op['s2']
            assert op['op']=='add' and (s,t) in [(1,1),(1,-1),(-1,1)]
            if s==-1:a,b=b,a
            ref=f'x{len(table)}'
            out.append(f'  let {ref} := {a} {"+" if s==t else "-"} {b}')
            table[op['dst']]=ref
        v=sorted(slp[name]['outputs'],key=lambda o:o['idx'])
        assert all(o['coef']=='1' and o['idx']==j for j,o in enumerate(v))
        return [table[o['var']] for o in v]
    l=stage('pre_A')
    r=stage('pre_B')
    for i in range(93):
        out.append(f'  let p{i} := {l[i]} * {r[i]}')
        table['p_'+str(i)]=f'p{i}'
    w=stage('post_C')
    out+=['  ⟨'+', '.join(w)+'⟩','','def product (a b : Nat → Int) : Mat :=','  ⟨'+',\n   '.join(' + '.join(f'a {5*i+j} * b {5*j+k}' for j in range(5)) for i in range(5) for k in range(5))+'⟩','']
    for i in range(25):
        out+=[f'theorem entry{i} (a b : Nat → Int) : (circuit a b).c{i} = (product a b).c{i} := by','  unfold circuit product','  dsimp only','  grind','']
    out+=['theorem correct (a b : Nat → Int) : circuit a b = product a b := by',
          '  exact congrArg25 (circuit a b) (product a b) '+' '.join(f'(entry{i} a b)' for i in range(25)),'','#print axioms correct','end R11','']
    k=out.index('theorem correct (a b : Nat → Int) : circuit a b = product a b := by')
    out[k:k]=['theorem congrArg25 (x y : Mat)']+[f'    (h{i} : x.c{i} = y.c{i})' for i in range(25)]+['    : x = y := by','  cases x','  cases y','  simp_all','']
    return '\n'.join(out)
if __name__=='__main__':
    if len(sys.argv)>1:
        z=render(json.loads((HERE.parent/'r10_codex/slp_Z.json').read_text()))
        (HERE/'work/Example.lean').write_text(z.split('theorem entry3 ')[0]+'#print axioms entry0\nend R11\n')
    else:
        (HERE/'Witness.lean').write_text(render(json.loads((HERE/'slp_Z.json').read_text())))
