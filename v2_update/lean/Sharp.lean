import Algebraic
namespace Algebraic

def lo : Int := 117688863630551158227932956670640
def scale : Int := 1000000000000000000000000000000

theorem interval : disc lo scale < 0 ∧ 0 < disc (lo+1) scale := by decide

theorem strict_floor (m n u v w z : Int) (hm : 0 < m) (hn : 0 < n)
    (hu : 0 < u) (hv : 0 < v) (hz : 0 < z) :
    ¬ (0 ≤ outside lo scale m n u v w z ∧ 0 ≤ inside₁ lo scale m n u v w z ∧
       0 ≤ inside₂ lo scale m n u v w z ∧ 0 ≤ outside lo scale m n z v w u) :=
  obstruction lo scale m n u v w z (by decide) (by decide) interval.1 hm hn hu hv hz

def m₀ : Int := 188909760
def n₀ : Int := 790267397
def u₀ : Int := 1642310260662796755289176383730642
def v₀ : Int := 830378847707264737048255774758401
def w₀ : Int := 1293202535777559732514112431059000

/- The two exterior weights coincide. The fourth residual equals the first. -/
theorem upper : 0 < m₀ ∧ 0 < n₀ ∧ 0 < u₀ ∧ 0 < v₀ ∧ 0 < w₀ ∧
    0 < outside (lo+1) scale m₀ n₀ u₀ v₀ w₀ u₀ ∧
    0 < inside₁ (lo+1) scale m₀ n₀ u₀ v₀ w₀ u₀ ∧
    0 < inside₂ (lo+1) scale m₀ n₀ u₀ v₀ w₀ u₀ := by decide

#print axioms interval
#print axioms strict_floor
#print axioms upper
end Algebraic
