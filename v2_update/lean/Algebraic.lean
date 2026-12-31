import Init

/- Four-row obstruction, entirely over integers. N/D is variable.
   Input rows are multiplied by positive D*m*n^2 (second by D*m*n).
   m/n is the absolute curve parameter, u,v,w,z the row weights. -/
namespace Algebraic

def A (N D : Int) := 64 * D * (N + 112*D)
def B (N D : Int) := N*N - 120*N*D + 1952*D*D
def C (D : Int) := 48 * D * D
def disc (N D : Int) := (B N D)^2 - 4*(A N D)*(C D)
def poly (N D p q : Int) := A N D*p*p - B N D*p*q + C D*q*q

theorem positive {N D p q : Int} (hA : 0 < A N D) (hq : 0 < q)
    (hd : disc N D < 0) : 0 < poly N D p q := by
  have sq := Int.sq_nonneg (2*A N D*p - B N D*q)
  have more := Int.mul_pos (show 0 < -disc N D by omega) (Int.mul_pos hq hq)
  have eq : poly N D p q * (4 * A N D) =
      (2*A N D*p - B N D*q)^2 + (-disc N D) * (q*q) := by
    unfold poly disc
    grind
  apply Int.lt_of_mul_lt_mul_right _ (show 0 ≤ 4 * A N D by omega)
  rw [eq, Int.zero_mul]
  omega

def det (a b c d e f g h i : Int) :=
  a*(e*i-f*h) - d*(b*i+c*h) - g*(b*f+c*e)

/- The input inequalities need not be strict. The last two imply
   positivity of the first cofactor with no numerical eigensolver. -/
theorem nonneg {a b c d e f g h i u v w : Int}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) (hi : 0 < i)
    (hu : 0 < u) (hv : 0 < v)
    (r : 0 ≤ a*u-b*v-c*w) (s : 0 ≤ e*v-f*w-d*u)
    (t : 0 ≤ i*w-h*v-g*u) : 0 ≤ det a b c d e f g h i := by
  have du := Int.mul_pos hd hu
  have gu := Int.mul_pos hg hu
  have pr : 0 < i*(e*v-f*w)+f*(i*w-h*v) :=
    Int.add_pos (Int.mul_pos hi (by omega)) (Int.mul_pos hf (by omega))
  have ea : (e*i-f*h)*v = i*(e*v-f*w)+f*(i*w-h*v) := by grind
  have ca : 0 < e*i-f*h := by
    apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt hv)
    rw [ea, Int.zero_mul]
    exact pr
  have cb := Int.add_pos (Int.mul_pos hb hi) (Int.mul_pos hc hh)
  have cc := Int.add_pos (Int.mul_pos hb hf) (Int.mul_pos hc he)
  have eq : det a b c d e f g h i * u =
      (e*i-f*h)*(a*u-b*v-c*w) + (b*i+c*h)*(e*v-f*w-d*u)
      + (b*f+c*e)*(i*w-h*v-g*u) := by
    unfold det
    grind
  have prod : 0 ≤ det a b c d e f g h i * u := by
    rw [eq]
    exact Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt ca) r)
        (Int.mul_nonneg (Int.le_of_lt cb) s)) (Int.mul_nonneg (Int.le_of_lt cc) t)
  apply Int.le_of_mul_le_mul_right _ hu
  rw [Int.zero_mul]
  exact prod

def H (N D m n : Int) := m*((N-68*D)*n*n-64*D*m*m)
def J (D m n : Int) := D*n*(4*n*n+152*m*m)
def K (D m n : Int) := D*n*(4*n*n+32*m*m)
def U (D m n : Int) := D*(6*n*n+32*m*m)
def V (D m n : Int) := D*n*(6*n*n+112*m*m)
def W (D m n : Int) := D*m*(36*n*n+128*m*m)
def E (N D m n : Int) := m*n*(N-28*D)
def I (N D m n : Int) := m*n*n*(N-24*D)
def F (D m n : Int) := 16*D*m*n

theorem factor (N D m n : Int) :
    det (H N D m n) (J D m n) (K D m n) (U D m n) (E N D m n) (F D m n)
        (V D m n) (W D m n) (I N D m n) =
        -(m*n*n*n*N * poly N D (m*m) (n*n)) := by
  unfold det H J K U E F V W I poly A B C
  grind

def outside (N D m n u v w z : Int) :=
  m*((N-42*D)*n*n-32*D*m*m)*u - D*m*(26*n*n+32*m*m)*z - J D m n*v - K D m n*w
def inside₁ (N D m n u v w z : Int) :=
  E N D m n*v-F D m n*w-D*(3*n*n+16*m*m)*(u+z)
def inside₂ (N D m n u v w z : Int) :=
  I N D m n*w-W D m n*v-D*n*(3*n*n+56*m*m)*(u+z)

theorem obstruction (N D m n u v w z : Int) (hD : 0 < D) (hN : 28*D < N)
    (hdisc : disc N D < 0) (hm : 0 < m) (hn : 0 < n)
    (hu : 0 < u) (hv : 0 < v) (hz : 0 < z) :
    ¬ (0 ≤ outside N D m n u v w z ∧ 0 ≤ inside₁ N D m n u v w z ∧
       0 ≤ inside₂ N D m n u v w z ∧ 0 ≤ outside N D m n z v w u) := by
  rintro ⟨r,s,t,l⟩
  have r' : 0 ≤ H N D m n*(u+z)-J D m n*(2*v)-K D m n*(2*w) := by
    have eq : H N D m n*(u+z)-J D m n*(2*v)-K D m n*(2*w) =
        outside N D m n u v w z + outside N D m n z v w u := by
      unfold H outside
      grind
    rw [eq]
    exact Int.add_nonneg r l
  have s' : 0 ≤ E N D m n*(2*v)-F D m n*(2*w)-U D m n*(u+z) := by
    have eq : E N D m n*(2*v)-F D m n*(2*w)-U D m n*(u+z) =
        2*inside₁ N D m n u v w z := by
      unfold U inside₁
      grind
    omega
  have t' : 0 ≤ I N D m n*(2*w)-W D m n*(2*v)-V D m n*(u+z) := by
    have eq : I N D m n*(2*w)-W D m n*(2*v)-V D m n*(u+z) =
        2*inside₂ N D m n u v w z := by
      unfold V inside₂
      grind
    omega
  have pm := Int.mul_pos hm hm
  have pn := Int.mul_pos hn hn
  have dpos := Int.mul_pos hD hn
  have mn := Int.mul_pos hm hn
  have hj : 0 < J D m n := by
    unfold J
    exact Int.mul_pos dpos (Int.add_pos (Int.mul_pos (by omega) hn) (Int.mul_pos (by omega) hm))
  have hk : 0 < K D m n := by
    unfold K
    exact Int.mul_pos dpos (Int.add_pos (Int.mul_pos (by omega) hn) (Int.mul_pos (by omega) hm))
  have hU : 0 < U D m n := by
    unfold U
    exact Int.mul_pos hD (Int.add_pos (Int.mul_pos (by omega) hn) (Int.mul_pos (by omega) hm))
  have hV : 0 < V D m n := by
    unfold V
    exact Int.mul_pos dpos (Int.add_pos (Int.mul_pos (by omega) hn) (Int.mul_pos (by omega) hm))
  have hW : 0 < W D m n := by
    unfold W
    exact Int.mul_pos (Int.mul_pos hD hm) (Int.add_pos (Int.mul_pos (by omega) hn) (Int.mul_pos (by omega) hm))
  have hE : 0 < E N D m n := Int.mul_pos mn (by omega)
  have hI : 0 < I N D m n := Int.mul_pos (Int.mul_pos mn hn) (by omega)
  have hF : 0 < F D m n := Int.mul_pos (Int.mul_pos (by omega) hm) hn
  have hdet := nonneg hj hk hU hE hF hV hW hI (Int.add_pos hu hz)
    (show 0 < 2*v by omega) r' s' t'
  rw [factor] at hdet
  have ha : 0 < A N D := Int.mul_pos (by omega) (by omega)
  have hp := positive (p := m*m) ha pn hdisc
  have bad : 0 < m*n*n*n*N * poly N D (m*m) (n*n) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos mn hn) hn) (by omega)) hp
  omega

#print axioms positive
#print axioms factor
#print axioms nonneg
#print axioms obstruction
end Algebraic
