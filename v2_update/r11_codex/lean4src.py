"""Reflect a dyadic factored SLP as a numerator program. All scale costs remain in the JSON."""
from fractions import Fraction
from math import lcm
from pathlib import Path
import sys,json
def render(d):
    out=['import Init','namespace R11Q','set_option maxHeartbeats 4000000','set_option maxRecDepth 8192','structure Mat where']
    out += [f'  c{i} : Int' for i in range(16)]
    out+=['','/- Each register holds the numerator of its rational value. -/','def numerators (a b : Nat → Int) : Mat :=']
    reg={f'{p}_{j}':(f'{p} {j}',1) for p in ('a','b') for j in range(16)}
    def mul(k,x):
        return f'{k} * {x}' if k!=1 else x
    def stage(name,p):
        for op in d[name]['instructions']:
            if op['op']=='scale':
                x,dx=reg[op['x']];f=Fraction(op['coef'])
                assert f>0
                val,den=mul(f.numerator,x),dx*f.denominator
            else:
                x,dx=reg[op['x1']];y,dy=reg[op['x2']]
                s,t=op['s1'],op['s2']
                assert (s,t) in [(1,1),(-1,1),(1,-1)]
                if s==-1:x,dx,y,dy=y,dy,x,dx
                den=lcm(dx,dy)
                val=f'{mul(den//dx,x)} {"+" if s==t else "-"} {mul(den//dy,y)}'
            tag=f'x{len(reg)}'
            out.append(f'  let {tag} := {val}')
            reg[op['dst']]=(tag,den)
        for i,q in enumerate(sorted(d[name]['outputs'],key=lambda o:o['idx'])):
            assert q['idx']==i and q['coef']=='1'
            reg[f'{p}_{i}']=reg[q['var']]
    stage('Phi_A','ea');stage('Phi_B','eb');stage('U_tilde','u');stage('V_tilde','v')
    for i in range(48):
        x,m=reg[f'u_{i}'];y,n=reg[f'v_{i}']
        out.append(f'  let p{i} := {x} * {y}')
        reg[f'p_{i}']=(f'p{i}',m*n)
    stage('Wt_tilde','ec');stage('Phi_C','c')
    denoms=[reg[f'c_{i}'][1] for i in range(16)]
    out+=['  ⟨'+', '.join(reg[f'c_{i}'][0] for i in range(16))+'⟩','','def scaledProduct (a b : Nat → Int) : Mat :=','  ⟨'+',\n   '.join(mul(denoms[4*i+k],'('+' + '.join(f'a {4*i+j} * b {4*j+k}' for j in range(4))+')') for i in range(4) for k in range(4))+'⟩','']
    for i in range(16):
        out+=[f'theorem entry{i} (a b : Nat → Int) : (numerators a b).c{i} = (scaledProduct a b).c{i} := by','  unfold numerators scaledProduct','  dsimp only','  grind','']
    out+=['theorem assemble (x y : Mat)']+[f'    (h{i} : x.c{i} = y.c{i})' for i in range(16)]+['    : x = y := by','  cases x','  cases y','  simp_all','']
    out+=['theorem correct (a b : Nat → Int) : numerators a b = scaledProduct a b := by','  exact assemble (numerators a b) (scaledProduct a b) '+' '.join(f'(entry{i} a b)' for i in range(16)),'','#print axioms correct','end R11Q','']
    return '\n'.join(out)
if __name__=='__main__':
    Path(sys.argv[2]).write_text(render(json.loads(Path(sys.argv[1]).read_text())))
