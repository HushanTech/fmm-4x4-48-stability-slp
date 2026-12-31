"""Generate one Init-only module per witness, sharing signed and absolute coefficients."""
import json,sys
from pathlib import Path
from fractions import Fraction
from math import lcm
HERE=Path(__file__).resolve().parent

def render(doc,ns='R12Gamma'):
    U,V,W=([[Fraction(x) for x in v] for v in doc[k]] for k in 'UVW')
    D=lcm(*(x.denominator for mat in (U,V,W) for v in mat for x in v))
    assert D>0 and D&(D-1)==0
    n=D**3
    g=[int(n*sum(sum(map(abs,u))*sum(map(abs,v))*abs(w[i]) for u,v,w in zip(U,V,W))) for i in range(16)]
    assert max(g)<120*n
    out=['import Init','namespace '+ns,'set_option maxRecDepth 16384','set_option maxHeartbeats 12000000',
         'structure Mat where']+[f'  c{i} : Int' for i in range(16)]
    out+=['',f'def D : Int := {D}',
          '/- Each factor is multiplied by D. The identity map gives the signed tensor.',
          '   Absolute values and all-ones inputs evaluate the componentwise growth. -/',
          'def evaluate (f : Int → Int) (a b : Nat → Int) : Mat :=']
    def lin(v,s):
        return ' + '.join(f'f ({int(x*D)}) * {s}{i}' for i,x in enumerate(v) if x)
    for i,(u,v) in enumerate(zip(U,V)):
        out.append(f'  let p{i} := ({lin(u,"a ")}) * ({lin(v,"b ")})')
    out+=['  ⟨'+',\n   '.join(lin(col,'p') for col in zip(*W))+'⟩','',
          'def target (a b : Nat → Int) : Mat :=',
          '  ⟨'+',\n   '.join('D * D * D * ('+' + '.join(f'a {4*i+t} * b {4*t+j}' for t in range(4))+')' for i in range(4) for j in range(4))+'⟩','']
    left='evaluate (fun x => x) a b'
    for i in range(16):
        out += [f'theorem entry{i} (a b : Nat → Int) : ({left}).c{i} = (target a b).c{i} := by',
               '  unfold evaluate target D','  dsimp only','  grind','']
    out+=['theorem assemble (x y : Mat)']+[f'    (h{i} : x.c{i} = y.c{i})' for i in range(16)]+['    : x = y := by','  cases x','  cases y','  simp_all','']
    out+=[f'theorem correct (a b : Nat → Int) : {left} = target a b := by',
          f'  exact assemble ({left}) (target a b) '+' '.join(f'(entry{i} a b)' for i in range(16)),
          '', 'def growth := evaluate (fun n => (n.natAbs : Int)) (fun _ => 1) (fun _ => 1)',
          'def peak (m : Mat) : Int := '+'max m.c0 '+''.join(f'(max m.c{i} ' for i in range(1,15))+'m.c15'+')'*14,
          f'theorem bound : peak growth = {max(g)} ∧ peak growth < 120 * D * D * D := by',
          f'  have h : peak growth = {max(g)} := by decide +kernel',
          '  exact ⟨h, by rw [h]; decide +kernel⟩',
          '', '#print axioms correct','#print axioms bound','end '+ns,'']
    return '\n'.join(out)

if __name__=='__main__':
    for name in sys.argv[1:]:
        d=json.loads((HERE/(name+'.json')).read_text())
        (HERE/(name.capitalize()+'.lean')).write_text(render(d,'R12'+name.capitalize()))
