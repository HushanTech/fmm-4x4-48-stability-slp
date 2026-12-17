/-!
Formal Verification of the Mod-4 / Z Hensel Lifting Obstruction for
AlphaTensor's 4x4x4 Rank-47 F_2 Matrix Multiplication Algorithm.

Structure:
1. Universal Modular Bilinear Lifting Lemma (`mod4_jacobian_expansion`,
   `mod4_bilinear_obstruction`, `int_bilinear_obstruction`):
   Purely universal over `Int`, valid for any rank `R`, base decomposition
   `(U0, V0, W0)`, and parity-check support `Y`.
2. Bitwise and chunking bridges connecting `Array UInt32` bitmasks and
   chunked kernel evaluators to the mathematical `Int` definitions.
3. Concrete kernel-verified theorems on `alphatensor_4x4x4_r47_F2` + `y_min`
   (Hamming weight 126):
   - `alphatensor_r47_valid_mod2`: all 4096 Brent equations hold mod 2.
   - `alphatensor_r47_no_mod4_or_Z_lift`: no lift congruent to `(U0, V0, W0)`
     mod 2 satisfies the Brent equations mod 4 or over `Int`.
-/

-- ============================================================================
-- Section 1: Generic Sums and Universal Modular Bilinear Lifting Lemma
-- ============================================================================

/-- Brent tensor entry for 4x4 matrix multiplication (`A * B = C`), where
    indices `a = 4*i + j`, `b = 4*j' + k`, `c = 4*i' + k'`. -/
def brent4x4 (a b c : Nat) : Int :=
  if a / 4 == c / 4 && a % 4 == b / 4 && b % 4 == c % 4 then 1 else 0

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def sumRange (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

/-- Sum of `f` over a list `l`. -/
def listSum {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => f x + listSum xs f

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange]; rw [ih]; omega

theorem sumRange_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_succ_shift (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange] at ih ⊢
    rw [ih]
    omega

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    rw [ih]
    omega

theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    rw [ih]
    omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    rw [ih, Int.mul_add]

theorem sumRange_ite_eq (n a : Nat) (ha : a < n) (val : Int) :
    sumRange n (fun x => if a == x then val else 0) = val := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumRange]
    by_cases h : a = k
    · subst h
      have h0 : sumRange a (fun x => if a == x then val else 0) = 0 := by
        clear ha ih
        have hz : ∀ m, m ≤ a → sumRange m (fun x => if a == x then val else 0) = 0 := by
          intro m hm
          induction m with
          | zero => rfl
          | succ j ihj =>
            simp only [sumRange]
            rw [ihj (by omega)]
            have hne : (a == j) = false := beq_false_of_ne (by omega)
            simp [hne]
        exact hz a (Nat.le_refl a)
      rw [h0]
      simp
    · have ha' : a < k := by omega
      rw [ih ha']
      have hne : (a == k) = false := beq_false_of_ne h
      simp [hne]

theorem listSum_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ p ∈ l, f p = g p) :
    listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum]
    rw [h x (by simp), ih (fun p hp => h p (by simp [hp]))]

theorem listSum_add {α : Type} (l : List α) (f g : α → Int) :
    listSum l (fun p => f p + g p) = listSum l f + listSum l g := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum]
    rw [ih]
    omega

theorem listSum_sub {α : Type} (l : List α) (f g : α → Int) :
    listSum l (fun p => f p - g p) = listSum l f - listSum l g := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum]
    rw [ih]
    omega

theorem listSum_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    listSum l (fun p => c * f p) = c * listSum l f := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum]
    rw [ih, Int.mul_add]

theorem listSum_sumRange_comm {α : Type} (l : List α) (R : Nat) (f : α → Nat → Int) :
    listSum l (fun p => sumRange R (fun r => f p r)) =
    sumRange R (fun r => listSum l (fun p => f p r)) := by
  induction l with
  | nil =>
    simp only [listSum]
    rw [sumRange_zero]
  | cons x xs ih =>
    simp only [listSum]
    rw [ih, ← sumRange_add]

theorem listSum_partition_by {α : Type} (l : List α) (N : Nat) (key : α → Nat)
    (f : Nat → Int) (g : α → Int) (hk : ∀ p ∈ l, key p < N) :
    listSum l (fun p => f (key p) * g p) =
    sumRange N (fun x => f x * listSum l (fun p => if key p == x then g p else 0)) := by
  induction l with
  | nil =>
    simp only [listSum]
    have h0 : sumRange N (fun x => f x * 0) = 0 := by
      rw [sumRange_congr N _ (fun _ => 0) (fun i _ => Int.mul_zero (f i)), sumRange_zero]
    exact h0.symm
  | cons p ps ih =>
    simp only [listSum]
    have hp : key p < N := hk p (by simp)
    have hps : ∀ q ∈ ps, key q < N := fun q hq => hk q (by simp [hq])
    rw [ih hps]
    have hsplit : sumRange N (fun x => f x * ((if key p == x then g p else 0) +
        listSum ps (fun q => if key q == x then g q else 0))) =
      sumRange N (fun x => if key p == x then f (key p) * g p else 0) +
      sumRange N (fun x => f x * listSum ps (fun q => if key q == x then g q else 0)) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro x _
      by_cases hx : key p = x
      · subst hx; simp [Int.mul_add]
      · have hne : (key p == x) = false := beq_false_of_ne hx
        simp [hne]
    rw [hsplit, sumRange_ite_eq N (key p) hp (f (key p) * g p)]

theorem sumRange_mod2_zero (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → f i % 2 = 0) :
    sumRange n f % 2 = 0 := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have hk := h k (by omega)
    have ihk := ih (fun i hi => h i (by omega))
    omega

theorem listSum_mod4_zero {α : Type} (l : List α) (f : α → Int) (h : ∀ p ∈ l, f p % 4 = 0) :
    listSum l f % 4 = 0 := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum]
    have hx := h x (by simp)
    have ihx := ih (fun p hp => h p (by simp [hp]))
    omega

theorem mul2_expand (a da b db : Int) :
    (a + 2 * da) * (b + 2 * db) = a * b + 2 * (da * b + a * db + 2 * (da * db)) := by
  have h1 : a * (2 * db) = 2 * (a * db) := Int.mul_left_comm a 2 db
  have h2 : (2 * da) * b = 2 * (da * b) := Int.mul_assoc 2 da b
  have h3 : (2 * da) * (2 * db) = 2 * (2 * (da * db)) := by
    rw [Int.mul_assoc 2 da (2 * db), Int.mul_left_comm da 2 db]
  simp only [Int.add_mul, Int.mul_add, h1, h2, h3]
  omega

theorem rank1_diff_expand (u0 v0 w0 du dv dw : Int) :
    (u0 + 2 * du) * (v0 + 2 * dv) * (w0 + 2 * dw) - u0 * v0 * w0 =
    2 * (du * v0 * w0 + u0 * dv * w0 + u0 * v0 * dw) +
    4 * (du * dv * w0 + du * v0 * dw + u0 * dv * dw + 2 * du * dv * dw) := by
  rw [mul2_expand u0 du v0 dv, mul2_expand (u0 * v0) (du * v0 + u0 * dv + 2 * (du * dv)) w0 dw]
  have h1 : (du * v0 + u0 * dv + 2 * (du * dv)) * w0 =
      du * v0 * w0 + u0 * dv * w0 + 2 * (du * dv * w0) := by
    simp only [Int.add_mul, Int.mul_assoc]
  have h2 : (u0 * v0) * dw = u0 * v0 * dw := rfl
  have h3 : 2 * ((du * v0 + u0 * dv + 2 * (du * dv)) * dw) =
      2 * (du * v0 * dw) + 2 * (u0 * dv * dw) + 4 * (du * dv * dw) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have e4 : 2 * (2 * (du * (dv * dw))) = 4 * (du * (dv * dw)) := by
      rw [← Int.mul_assoc 2 2]; rfl
    rw [e4]
  rw [h1, h2, h3]
  simp only [Int.mul_add]
  have h5 : 2 * (2 * (du * dv * w0)) = 4 * (du * dv * w0) := by
    rw [← Int.mul_assoc 2 2]; rfl
  have h6 : 2 * (2 * (du * v0 * dw)) = 4 * (du * v0 * dw) := by
    rw [← Int.mul_assoc 2 2]; rfl
  have h7 : 2 * (2 * (u0 * dv * dw)) = 4 * (u0 * dv * dw) := by
    rw [← Int.mul_assoc 2 2]; rfl
  have h8 : 2 * (4 * (du * dv * dw)) = 4 * (2 * du * dv * dw) := by
    rw [← Int.mul_assoc 2 4, Int.mul_comm 2 4, Int.mul_assoc 4 2]; simp only [Int.mul_assoc]
  rw [h5, h6, h7, h8]
  omega

/-- Bilinear rank-`R` tensor evaluation `T(U, V, W)[a, b, c] = ∑_{r < R} U r a * V r b * W r c`. -/
def evalRank1 (U V W : Nat → Nat → Int) (R a b c : Nat) : Int :=
  sumRange R (fun r => U r a * V r b * W r c)

/-- Jacobian contraction along `U`: `∑_{(ya,b,c) ∈ Y, ya = a} V0 r b * W0 r c`. -/
def jacU (V0 W0 : Nat → Nat → Int) (Y : List (Nat × Nat × Nat)) (r a : Nat) : Int :=
  listSum Y (fun p => if p.1 == a then V0 r p.2.1 * W0 r p.2.2 else 0)

/-- Jacobian contraction along `V`: `∑_{(a,yb,c) ∈ Y, yb = b} U0 r a * W0 r c`. -/
def jacV (U0 W0 : Nat → Nat → Int) (Y : List (Nat × Nat × Nat)) (r b : Nat) : Int :=
  listSum Y (fun p => if p.2.1 == b then U0 r p.1 * W0 r p.2.2 else 0)

/-- Jacobian contraction along `W`: `∑_{(a,b,yc) ∈ Y, yc = c} U0 r a * V0 r b`. -/
def jacW (U0 V0 : Nat → Nat → Int) (Y : List (Nat × Nat × Nat)) (r c : Nat) : Int :=
  listSum Y (fun p => if p.2.2 == c then U0 r p.1 * V0 r p.2.1 else 0)

/-- Universal mod-4 Jacobian expansion: for any `(U, V, W) ≡ (U0, V0, W0) (mod 2)`
    and any parity-check support list `Y`, the mod-4 difference over `Y` equals
    `2 * y^T J_F2 (dU, dV, dW) (mod 4)`. -/
theorem mod4_jacobian_expansion
    (R : Nat) (U0 V0 W0 U V W : Nat → Nat → Int)
    (Y : List (Nat × Nat × Nat))
    (hY : ∀ p ∈ Y, p.1 < 16 ∧ p.2.1 < 16 ∧ p.2.2 < 16)
    (hU : ∀ r a, r < R → a < 16 → U r a % 2 = U0 r a)
    (hV : ∀ r b, r < R → b < 16 → V r b % 2 = V0 r b)
    (hW : ∀ r c, r < R → c < 16 → W r c % 2 = W0 r c) :
    (listSum Y (fun p => evalRank1 U V W R p.1 p.2.1 p.2.2 - evalRank1 U0 V0 W0 R p.1 p.2.1 p.2.2)) % 4 =
      (2 * sumRange R (fun r =>
        sumRange 16 (fun a => ((U r a - U0 r a) / 2) * jacU V0 W0 Y r a) +
        sumRange 16 (fun b => ((V r b - V0 r b) / 2) * jacV U0 W0 Y r b) +
        sumRange 16 (fun c => ((W r c - W0 r c) / 2) * jacW U0 V0 Y r c))) % 4 := by
  let dU := fun r a => (U r a - U0 r a) / 2
  let dV := fun r b => (V r b - V0 r b) / 2
  let dW := fun r c => (W r c - W0 r c) / 2
  have hDiff : ∀ p ∈ Y,
      evalRank1 U V W R p.1 p.2.1 p.2.2 - evalRank1 U0 V0 W0 R p.1 p.2.1 p.2.2 =
      2 * sumRange R (fun r =>
        dU r p.1 * V0 r p.2.1 * W0 r p.2.2 +
        U0 r p.1 * dV r p.2.1 * W0 r p.2.2 +
        U0 r p.1 * V0 r p.2.1 * dW r p.2.2) +
      4 * sumRange R (fun r =>
        dU r p.1 * dV r p.2.1 * W0 r p.2.2 +
        dU r p.1 * V0 r p.2.1 * dW r p.2.2 +
        U0 r p.1 * dV r p.2.1 * dW r p.2.2 +
        2 * dU r p.1 * dV r p.2.1 * dW r p.2.2) := by
    intro p hp
    obtain ⟨ha, hb, hc⟩ := hY p hp
    unfold evalRank1
    rw [← sumRange_sub, ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add]
    apply sumRange_congr
    intro r hr
    have eU : U r p.1 = U0 r p.1 + 2 * dU r p.1 := by have := hU r p.1 hr ha; dsimp [dU]; omega
    have eV : V r p.2.1 = V0 r p.2.1 + 2 * dV r p.2.1 := by have := hV r p.2.1 hr hb; dsimp [dV]; omega
    have eW : W r p.2.2 = W0 r p.2.2 + 2 * dW r p.2.2 := by have := hW r p.2.2 hr hc; dsimp [dW]; omega
    rw [eU, eV, eW]
    exact rank1_diff_expand (U0 r p.1) (V0 r p.2.1) (W0 r p.2.2) (dU r p.1) (dV r p.2.1) (dW r p.2.2)
  rw [listSum_congr Y _ _ hDiff, listSum_add, listSum_mul_left, listSum_mul_left]
  have hSwap : listSum Y (fun p => sumRange R (fun r =>
      dU r p.1 * V0 r p.2.1 * W0 r p.2.2 +
      U0 r p.1 * dV r p.2.1 * W0 r p.2.2 +
      U0 r p.1 * V0 r p.2.1 * dW r p.2.2)) =
    sumRange R (fun r =>
      sumRange 16 (fun a => dU r a * jacU V0 W0 Y r a) +
      sumRange 16 (fun b => dV r b * jacV U0 W0 Y r b) +
      sumRange 16 (fun c => dW r c * jacW U0 V0 Y r c)) := by
    rw [listSum_sumRange_comm]
    apply sumRange_congr
    intro r _
    rw [listSum_congr Y _ (fun p =>
        dU r p.1 * (V0 r p.2.1 * W0 r p.2.2) +
        dV r p.2.1 * (U0 r p.1 * W0 r p.2.2) +
        dW r p.2.2 * (U0 r p.1 * V0 r p.2.1)) (fun p _ => by
          have t1 : dU r p.1 * V0 r p.2.1 * W0 r p.2.2 = dU r p.1 * (V0 r p.2.1 * W0 r p.2.2) := Int.mul_assoc _ _ _
          have t2 : U0 r p.1 * dV r p.2.1 * W0 r p.2.2 = dV r p.2.1 * (U0 r p.1 * W0 r p.2.2) := by
            rw [Int.mul_comm (U0 r p.1) (dV r p.2.1), Int.mul_assoc]
          have t3 : U0 r p.1 * V0 r p.2.1 * dW r p.2.2 = dW r p.2.2 * (U0 r p.1 * V0 r p.2.1) := by
            rw [Int.mul_comm]
          rw [t1, t2, t3])]
    rw [listSum_add, listSum_add]
    have hA := listSum_partition_by Y 16 Prod.fst (dU r) (fun p => V0 r p.2.1 * W0 r p.2.2) (fun p hp => (hY p hp).1)
    have hB := listSum_partition_by Y 16 (fun p => p.2.1) (dV r) (fun p => U0 r p.1 * W0 r p.2.2) (fun p hp => (hY p hp).2.1)
    have hC := listSum_partition_by Y 16 (fun p => p.2.2) (dW r) (fun p => U0 r p.1 * V0 r p.2.1) (fun p hp => (hY p hp).2.2)
    rw [hA, hB, hC]
    rfl
  rw [hSwap]
  dsimp only [dU, dV, dW]
  omega

/-- Universal Modular Bilinear Lifting Obstruction Lemma:
    If `Y` is in `coker(J_F2)` (all three Jacobian contractions vanish mod 2) and
    `∑_{(a,b,c) ∈ Y} (brent4x4 a b c - T0[a,b,c]) ≡ 2 (mod 4)`, then NO integer
    lift `(U, V, W) ≡ (U0, V0, W0) (mod 2)` can match `brent4x4` modulo 4. -/
theorem mod4_bilinear_obstruction
    (R : Nat) (U0 V0 W0 U V W : Nat → Nat → Int)
    (Y : List (Nat × Nat × Nat))
    (hY : ∀ p ∈ Y, p.1 < 16 ∧ p.2.1 < 16 ∧ p.2.2 < 16)
    (_hU0 : ∀ r a, r < R → a < 16 → U0 r a = 0 ∨ U0 r a = 1)
    (_hV0 : ∀ r b, r < R → b < 16 → V0 r b = 0 ∨ V0 r b = 1)
    (_hW0 : ∀ r c, r < R → c < 16 → W0 r c = 0 ∨ W0 r c = 1)
    (hU : ∀ r a, r < R → a < 16 → U r a % 2 = U0 r a)
    (hV : ∀ r b, r < R → b < 16 → V r b % 2 = V0 r b)
    (hW : ∀ r c, r < R → c < 16 → W r c % 2 = W0 r c)
    (hJacU : ∀ r a, r < R → a < 16 → jacU V0 W0 Y r a % 2 = 0)
    (hJacV : ∀ r b, r < R → b < 16 → jacV U0 W0 Y r b % 2 = 0)
    (hJacW : ∀ r c, r < R → c < 16 → jacW U0 V0 Y r c % 2 = 0)
    (hE1 : (listSum Y (fun p => brent4x4 p.1 p.2.1 p.2.2 - evalRank1 U0 V0 W0 R p.1 p.2.1 p.2.2)) % 4 = 2)
    (hLift : ∀ a b c, a < 16 → b < 16 → c < 16 → evalRank1 U V W R a b c % 4 = brent4x4 a b c % 4) :
    False := by
  have hExp := mod4_jacobian_expansion R U0 V0 W0 U V W Y hY hU hV hW
  let S : Int := sumRange R (fun r =>
      sumRange 16 (fun a => ((U r a - U0 r a) / 2) * jacU V0 W0 Y r a) +
      sumRange 16 (fun b => ((V r b - V0 r b) / 2) * jacV U0 W0 Y r b) +
      sumRange 16 (fun c => ((W r c - W0 r c) / 2) * jacW U0 V0 Y r c))
  have hEvenSum : S % 2 = 0 := by
    apply sumRange_mod2_zero
    intro r hr
    have eA : sumRange 16 (fun a => ((U r a - U0 r a) / 2) * jacU V0 W0 Y r a) % 2 = 0 := by
      apply sumRange_mod2_zero; intro a ha
      have hj := hJacU r a hr ha
      have hmul : ∃ k, jacU V0 W0 Y r a = 2 * k := ⟨jacU V0 W0 Y r a / 2, by omega⟩
      rcases hmul with ⟨k, hk⟩
      rw [hk, ← Int.mul_assoc, Int.mul_comm _ 2, Int.mul_assoc]; omega
    have eB : sumRange 16 (fun b => ((V r b - V0 r b) / 2) * jacV U0 W0 Y r b) % 2 = 0 := by
      apply sumRange_mod2_zero; intro b hb
      have hj := hJacV r b hr hb
      have hmul : ∃ k, jacV U0 W0 Y r b = 2 * k := ⟨jacV U0 W0 Y r b / 2, by omega⟩
      rcases hmul with ⟨k, hk⟩
      rw [hk, ← Int.mul_assoc, Int.mul_comm _ 2, Int.mul_assoc]; omega
    have eC : sumRange 16 (fun c => ((W r c - W0 r c) / 2) * jacW U0 V0 Y r c) % 2 = 0 := by
      apply sumRange_mod2_zero; intro c hc
      have hj := hJacW r c hr hc
      have hmul : ∃ k, jacW U0 V0 Y r c = 2 * k := ⟨jacW U0 V0 Y r c / 2, by omega⟩
      rcases hmul with ⟨k, hk⟩
      rw [hk, ← Int.mul_assoc, Int.mul_comm _ 2, Int.mul_assoc]; omega
    omega
  have hM : S = 2 * (S / 2) := by omega
  have hDiffZero : (listSum Y (fun p => evalRank1 U V W R p.1 p.2.1 p.2.2 - evalRank1 U0 V0 W0 R p.1 p.2.1 p.2.2)) % 4 = 0 := by
    rw [hExp]
    change (2 * S) % 4 = 0
    rw [hM, ← Int.mul_assoc]
    have : (2 : Int) * 2 * (S / 2) = 4 * (S / 2) := rfl
    rw [this]; omega
  have hLiftZero : (listSum Y (fun p => evalRank1 U V W R p.1 p.2.1 p.2.2 - brent4x4 p.1 p.2.1 p.2.2)) % 4 = 0 := by
    apply listSum_mod4_zero
    intro p hp
    obtain ⟨ha, hb, hc⟩ := hY p hp
    have := hLift p.1 p.2.1 p.2.2 ha hb hc
    omega
  have hRel : listSum Y (fun p => evalRank1 U V W R p.1 p.2.1 p.2.2 - brent4x4 p.1 p.2.1 p.2.2) =
      listSum Y (fun p => evalRank1 U V W R p.1 p.2.1 p.2.2 - evalRank1 U0 V0 W0 R p.1 p.2.1 p.2.2) -
      listSum Y (fun p => brent4x4 p.1 p.2.1 p.2.2 - evalRank1 U0 V0 W0 R p.1 p.2.1 p.2.2) := by
    rw [← listSum_sub]
    apply listSum_congr
    intro p _
    omega
  rw [hRel] at hLiftZero
  omega

/-- Immediate integer-lifting corollary of `mod4_bilinear_obstruction`. -/
theorem int_bilinear_obstruction
    (R : Nat) (U0 V0 W0 U V W : Nat → Nat → Int)
    (Y : List (Nat × Nat × Nat))
    (hY : ∀ p ∈ Y, p.1 < 16 ∧ p.2.1 < 16 ∧ p.2.2 < 16)
    (hU0 : ∀ r a, r < R → a < 16 → U0 r a = 0 ∨ U0 r a = 1)
    (hV0 : ∀ r b, r < R → b < 16 → V0 r b = 0 ∨ V0 r b = 1)
    (hW0 : ∀ r c, r < R → c < 16 → W0 r c = 0 ∨ W0 r c = 1)
    (hU : ∀ r a, r < R → a < 16 → U r a % 2 = U0 r a)
    (hV : ∀ r b, r < R → b < 16 → V r b % 2 = V0 r b)
    (hW : ∀ r c, r < R → c < 16 → W r c % 2 = W0 r c)
    (hJacU : ∀ r a, r < R → a < 16 → jacU V0 W0 Y r a % 2 = 0)
    (hJacV : ∀ r b, r < R → b < 16 → jacV U0 W0 Y r b % 2 = 0)
    (hJacW : ∀ r c, r < R → c < 16 → jacW U0 V0 Y r c % 2 = 0)
    (hE1 : (listSum Y (fun p => brent4x4 p.1 p.2.1 p.2.2 - evalRank1 U0 V0 W0 R p.1 p.2.1 p.2.2)) % 4 = 2)
    (hExact : ∀ a b c, a < 16 → b < 16 → c < 16 → evalRank1 U V W R a b c = brent4x4 a b c) :
    False :=
  mod4_bilinear_obstruction R U0 V0 W0 U V W Y hY hU0 hV0 hW0 hU hV hW hJacU hJacV hJacW hE1
    (fun a b c ha hb hc => by rw [hExact a b c ha hb hc])

-- ============================================================================
-- Section 2: Bitwise & Chunking Bridges
-- ============================================================================

theorem testBit_one_shiftLeft (i j : Nat) : (1 <<< i).testBit j = decide (i = j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hij : i = j
  · subst hij
    simp [Nat.sub_self, Nat.testBit_zero]
  · by_cases hle : i ≤ j
    · have hsub : j - i = (j - i - 1) + 1 := by omega
      rw [hsub, Nat.testBit_succ]
      simp [Nat.zero_testBit, hij]
    · simp [hle, hij]

theorem testBit_iff_and_shift (m i : Nat) : ((m &&& (1 <<< i)) != 0) = m.testBit i := by
  by_cases h : m.testBit i
  · rw [h]
    simp only [bne_iff_ne, ne_eq]
    intro h0
    have h1 := congrArg (fun x => x.testBit i) h0
    rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit, h] at h1
    simp at h1
  · simp only [Bool.not_eq_true] at h
    rw [h, bne_eq_false_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit]
    by_cases hij : i = j
    · subst hij; simp [h]
    · simp [hij]

def bitInt (m i : Nat) : Int := if m.testBit i then 1 else 0

theorem bitInt_zero_or_one (m i : Nat) : bitInt m i = 0 ∨ bitInt m i = 1 := by
  unfold bitInt
  cases m.testBit i <;> simp

/-- 4-element list chunking to keep kernel reduction depth bounded (`<= 16`). -/
def chunks4 {α : Type} : List α → List (List α)
  | a :: b :: c :: d :: rest => [a, b, c, d] :: chunks4 rest
  | xs => [xs]

theorem all_chunks4 {α : Type} (xs : List α) (P : α → Bool) :
    (chunks4 xs).all (fun c => c.all P) = xs.all P := by
  match xs with
  | a :: b :: c :: d :: rest =>
    simp only [chunks4, List.all_cons]
    rw [all_chunks4 rest P]
    simp [Bool.and_assoc]
  | [] => rfl
  | [a] => simp [chunks4]
  | [a, b] => simp [chunks4]
  | [a, b, c] => simp [chunks4]

theorem listSum_chunks4 {α : Type} (xs : List α) (f : α → Int) :
    listSum (chunks4 xs) (fun c => listSum c f) = listSum xs f := by
  match xs with
  | a :: b :: c :: d :: rest =>
    simp only [chunks4, listSum]
    rw [listSum_chunks4 rest f]
    omega
  | [] => simp [chunks4, listSum]
  | [a] => simp [chunks4, listSum]
  | [a, b] => simp [chunks4, listSum]
  | [a, b, c] => simp [chunks4, listSum]

def listXor {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x ^^^ listXor xs f

def listXor3 {α : Type} (l : List α) (f : α → Nat × Nat × Nat) : Nat × Nat × Nat :=
  match l with
  | [] => (0, 0, 0)
  | x :: xs =>
    let r := listXor3 xs f
    let v := f x
    (v.1 ^^^ r.1, v.2.1 ^^^ r.2.1, v.2.2 ^^^ r.2.2)

theorem listXor3_fst {α : Type} (l : List α) (f : α → Nat × Nat × Nat) :
    (listXor3 l f).1 = listXor l (fun x => (f x).1) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [listXor3, listXor]; rw [ih]

theorem listXor3_snd_fst {α : Type} (l : List α) (f : α → Nat × Nat × Nat) :
    (listXor3 l f).2.1 = listXor l (fun x => (f x).2.1) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [listXor3, listXor]; rw [ih]

theorem listXor3_snd_snd {α : Type} (l : List α) (f : α → Nat × Nat × Nat) :
    (listXor3 l f).2.2 = listXor l (fun x => (f x).2.2) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [listXor3, listXor]; rw [ih]

theorem listXor_chunks4 {α : Type} (xs : List α) (f : α → Nat) :
    listXor (chunks4 xs) (fun c => listXor c f) = listXor xs f := by
  match xs with
  | a :: b :: c :: d :: rest =>
    simp only [chunks4, listXor]
    rw [listXor_chunks4 rest f, Nat.xor_zero]
    simp only [Nat.xor_assoc]
  | [] => simp [chunks4, listXor]
  | [a] => simp [chunks4, listXor]
  | [a, b] => simp [chunks4, listXor]
  | [a, b, c] => simp [chunks4, listXor]

theorem listXor3_chunks4 {α : Type} (xs : List α) (f : α → Nat × Nat × Nat) :
    listXor3 (chunks4 xs) (fun c => listXor3 c f) = listXor3 xs f := by
  have h1 : (listXor3 (chunks4 xs) (fun c => listXor3 c f)).1 = (listXor3 xs f).1 := by
    rw [listXor3_fst, listXor3_fst]
    simp only [listXor3_fst]
    exact listXor_chunks4 xs (fun x => (f x).1)
  have h2 : (listXor3 (chunks4 xs) (fun c => listXor3 c f)).2.1 = (listXor3 xs f).2.1 := by
    rw [listXor3_snd_fst, listXor3_snd_fst]
    simp only [listXor3_snd_fst]
    exact listXor_chunks4 xs (fun x => (f x).2.1)
  have h3 : (listXor3 (chunks4 xs) (fun c => listXor3 c f)).2.2 = (listXor3 xs f).2.2 := by
    rw [listXor3_snd_snd, listXor3_snd_snd]
    simp only [listXor3_snd_snd]
    exact listXor_chunks4 xs (fun x => (f x).2.2)
  ext <;> assumption

theorem listXor3_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat × Nat × Nat) :
    listXor3 (l.map g) f = listXor3 l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listXor3]; rw [ih]

theorem bitInt_listXor_eq_listSum {α : Type} (l : List α) (cond : α → Bool) (key : α → Nat) (x : Nat) :
    bitInt (listXor l (fun p => if cond p then 1 <<< key p else 0)) x =
    (listSum l (fun p => if key p == x then (if cond p then (1 : Int) else 0) else 0)) % 2 := by
  induction l with
  | nil => simp [listXor, bitInt, Nat.zero_testBit, listSum]
  | cons p ps ih =>
    simp only [listXor, listSum]
    unfold bitInt at ih ⊢
    rw [Nat.testBit_xor]
    have hbit : (if (if cond p then 1 <<< key p else 0).testBit x then (1 : Int) else 0) =
        if key p == x then (if cond p then 1 else 0) else 0 := by
      cases cond p
      · simp [Nat.zero_testBit]
      · simp only [↓reduceIte, testBit_one_shiftLeft]
        by_cases hkx : key p = x
        · subst hkx; simp
        · have hne : (key p == x) = false := beq_false_of_ne hkx
          simp [hne, hkx]
    rw [← hbit]
    cases hb1 : (if cond p then 1 <<< key p else 0).testBit x <;>
    cases hb2 : (listXor ps fun p => if cond p then 1 <<< key p else 0).testBit x
    · rw [hb2] at ih
      simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.false_eq_true, ↓reduceIte] at ih
      omega
    · rw [hb2] at ih
      simp only [Bool.false_xor, ↓reduceIte, Bool.false_eq_true]
      simp only [↓reduceIte] at ih
      omega
    · rw [hb2] at ih
      simp only [Bool.true_xor, Bool.not_false, ↓reduceIte]
      simp only [Bool.false_eq_true, ↓reduceIte] at ih
      omega
    · rw [hb2] at ih
      simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [↓reduceIte] at ih
      omega

theorem sumRange_zip3_eq (us vs ws : List UInt32) (g : Nat → Nat → Nat → Int)
    (huv : us.length = vs.length) (hvw : vs.length = ws.length) :
    sumRange us.length (fun r => g ((us[r]?).getD 0).toNat ((vs[r]?).getD 0).toNat ((ws[r]?).getD 0).toNat) =
    listSum ((us.zip (vs.zip ws)).map (fun (u, v, w) => (u.toNat, v.toNat, w.toNat)))
      (fun (u, v, w) => g u v w) := by
  induction us generalizing vs ws with
  | nil =>
    cases vs <;> cases ws <;> simp_all [sumRange, listSum]
  | cons u us' ih =>
    cases vs with
    | nil => simp at huv
    | cons v vs' =>
      cases ws with
      | nil => simp at hvw
      | cons w ws' =>
        simp only [List.length_cons] at huv hvw ⊢
        rw [sumRange_succ_shift, List.zip_cons_cons, List.zip_cons_cons, List.map_cons, listSum]
        simp only [List.getElem?_cons_zero, Option.getD_some]
        congr 1
        have h1 := ih vs' ws' (by omega) (by omega)
        rw [← h1]
        apply sumRange_congr
        intro i _
        simp only [List.getElem?_cons_succ]

theorem mem_zip3_of_lt (us vs ws : List UInt32) (r : Nat)
    (huv : us.length = vs.length) (hvw : vs.length = ws.length) (hr : r < us.length) :
    (((us[r]?).getD 0).toNat, ((vs[r]?).getD 0).toNat, ((ws[r]?).getD 0).toNat) ∈
      (us.zip (vs.zip ws)).map (fun (u, v, w) => (u.toNat, v.toNat, w.toNat)) := by
  induction us generalizing vs ws r with
  | nil => simp at hr
  | cons u us' ih =>
    cases vs with
    | nil => simp at huv
    | cons v vs' =>
      cases ws with
      | nil => simp at hvw
      | cons w ws' =>
        simp only [List.zip_cons_cons, List.map_cons, List.mem_cons]
        cases r with
        | zero =>
          left; simp
        | succ k =>
          right
          simp only [List.getElem?_cons_succ]
          exact ih vs' ws' k (by simp_all) (by simp_all) (by simp_all)

-- ============================================================================
-- Section 3: Concrete AlphaTensor 4x4x4 Rank-47 Data & y_min Certificate
-- ============================================================================

-- BEGIN GENERATED DATA
-- Auto-generated by gen_lean_data.py from:
--   r01/manifest/witnesses/alphatensor_4x4x4_r47_F2.json
--   r02/track_b_hensel_screen/y_min_obstruction_cert.json

def uMasks : Array UInt32 := #[
  4, 100, 84, 68, 1, 257, 1281, 871,
  12290, 24578, 8194, 12375, 25863, 4096, 36872, 32776,
  769, 39432, 2568, 2056, 32, 168, 49160, 49240,
  18472, 1024, 136, 152, 27144, 49320, 8, 3080,
  4368, 12456, 34944, 3176, 17472, 8736, 2, 3224,
  16384, 16, 920, 4744, 512, 33816, 38152
]

def vMasks : Array UInt32 := #[
  256, 2192, 1029, 3477, 1, 923, 770, 144,
  69, 800, 885, 5, 768, 12358, 12290, 29698,
  152, 12288, 12320, 47136, 22720, 20544, 21504, 1024,
  22560, 39426, 53320, 36872, 32, 20480, 4096, 38912,
  14, 64, 57344, 2048, 3584, 224, 16, 36864,
  22048, 37900, 8, 12360, 12456, 37890, 2
]

def wMasks : Array UInt32 := #[
  19, 24, 20, 16, 261, 256, 258, 8,
  4100, 4098, 4096, 4, 2, 21504, 30210, 29728,
  264, 42498, 43778, 35616, 32912, 49364, 28772, 100,
  32800, 800, 34000, 3288, 40962, 49252, 31711, 2984,
  1024, 49156, 33824, 168, 32, 32768, 4105, 3240,
  12320, 1104, 3080, 33792, 35072, 1056, 1538
]

def yCoords : List (Nat × Nat × Nat) := [
  (0, 1, 9), (0, 1, 10), (0, 2, 10), (0, 4, 14), (0, 9, 5), (0, 10, 5),
  (0, 10, 6), (1, 0, 10), (1, 5, 14), (1, 8, 10), (3, 1, 2), (3, 1, 13),
  (3, 3, 15), (3, 5, 0), (3, 5, 8), (3, 13, 9), (3, 13, 10), (3, 13, 14),
  (3, 14, 10), (4, 1, 14), (4, 3, 13), (4, 12, 5), (4, 13, 12), (4, 14, 5),
  (4, 15, 5), (4, 15, 13), (5, 5, 14), (5, 6, 9), (5, 13, 2), (5, 14, 9),
  (6, 1, 9), (6, 1, 10), (6, 2, 10), (6, 5, 6), (6, 9, 9), (6, 9, 10),
  (6, 10, 10), (7, 1, 13), (7, 1, 14), (7, 3, 13), (7, 3, 15), (7, 5, 2),
  (7, 5, 8), (7, 6, 9), (7, 13, 9), (7, 13, 10), (7, 14, 9), (7, 14, 10),
  (7, 15, 13), (8, 1, 9), (8, 1, 10), (8, 2, 10), (8, 3, 14), (8, 9, 5),
  (8, 10, 5), (8, 10, 6), (9, 1, 5), (9, 1, 9), (9, 1, 10), (9, 2, 6),
  (9, 2, 10), (9, 3, 14), (9, 7, 14), (10, 12, 10), (10, 13, 10), (10, 15, 10),
  (11, 2, 14), (11, 3, 15), (11, 5, 0), (11, 5, 8), (11, 5, 14), (11, 13, 9),
  (11, 13, 10), (11, 14, 10), (12, 1, 9), (12, 1, 10), (12, 1, 13), (12, 1, 14),
  (12, 2, 10), (12, 2, 14), (12, 9, 5), (12, 10, 5), (12, 10, 6), (12, 12, 11),
  (12, 12, 13), (12, 13, 9), (12, 13, 11), (12, 14, 1), (12, 14, 13), (12, 15, 11),
  (12, 15, 13), (13, 1, 13), (13, 1, 14), (13, 2, 14), (13, 4, 6), (13, 5, 6),
  (13, 7, 6), (13, 7, 9), (14, 1, 9), (14, 1, 10), (14, 2, 10), (14, 3, 4),
  (14, 5, 6), (14, 5, 14), (14, 8, 9), (14, 9, 9), (14, 9, 10), (14, 10, 10),
  (14, 12, 4), (14, 12, 14), (14, 13, 2), (14, 13, 14), (14, 14, 4), (14, 14, 6),
  (14, 14, 9), (14, 15, 14), (15, 1, 2), (15, 1, 14), (15, 12, 6), (15, 12, 9),
  (15, 13, 6), (15, 13, 13), (15, 13, 14), (15, 14, 14), (15, 15, 6), (15, 15, 9)
]

-- END GENERATED DATA

def uvwNat : List (Nat × Nat × Nat) :=
  (uMasks.toList.zip (vMasks.toList.zip wMasks.toList)).map
    (fun (u, v, w) => (u.toNat, v.toNat, w.toNat))

def U0 (r a : Nat) : Int := bitInt ((uMasks.toList[r]?).getD 0).toNat a
def V0 (r b : Nat) : Int := bitInt ((vMasks.toList[r]?).getD 0).toNat b
def W0 (r c : Nat) : Int := bitInt ((wMasks.toList[r]?).getD 0).toNat c

theorem uMasks_len : uMasks.toList.length = 47 := by rfl
theorem vMasks_len : vMasks.toList.length = 47 := by rfl
theorem wMasks_len : wMasks.toList.length = 47 := by rfl

theorem evalRank1_eq_listSum (a b c : Nat) :
    evalRank1 U0 V0 W0 47 a b c =
    listSum uvwNat (fun (u, v, w) => bitInt u a * bitInt v b * bitInt w c) := by
  unfold evalRank1 U0 V0 W0 uvwNat
  rw [← uMasks_len]
  exact sumRange_zip3_eq uMasks.toList vMasks.toList wMasks.toList
    (fun u v w => bitInt u a * bitInt v b * bitInt w c)
    (by rw [uMasks_len, vMasks_len]) (by rw [vMasks_len, wMasks_len])

-- Check 1: Fast Mod-2 Brent Verification (256 (a,b) pairs x 16-bit XOR mask)

def filterA (aBit : Nat) (l : List (Nat × Nat × Nat)) : List (Nat × Nat) :=
  match l with
  | [] => []
  | (u, v, w) :: rest =>
    if (u &&& aBit) != 0 then (v, w) :: filterA aBit rest
    else filterA aBit rest

def evalB (bBit : Nat) (vws : List (Nat × Nat)) (acc : Nat) : Nat :=
  match vws with
  | [] => acc
  | (v, w) :: rest =>
    if (v &&& bBit) != 0 then evalB bBit rest (acc ^^^ w)
    else evalB bBit rest acc

def brentMaskNat (a b : Nat) : Nat :=
  if a % 4 == b / 4 then 1 <<< ((a / 4) * 4 + (b % 4)) else 0

/-- Fast 16-bit XOR mask evaluator for fixed `(a, b)` across all 47 rank-1 terms. -/
def evalC16Mask (a b : Nat) : Nat :=
  evalB (1 <<< b) (filterA (1 <<< a) uvwNat) 0

def checkMod2B (a b : Nat) (vws : List (Nat × Nat)) : Bool :=
  match b with
  | 0 => true
  | b' + 1 => (evalB (1 <<< b') vws 0 == brentMaskNat a b') && checkMod2B a b' vws

def checkMod2A (a bLim : Nat) : Bool :=
  match a with
  | 0 => true
  | a' + 1 => checkMod2B a' bLim (filterA (1 <<< a') uvwNat) && checkMod2A a' bLim

theorem checkMod2_kernel : checkMod2A 16 16 = true := by rfl

theorem checkMod2B_sound (a b b' : Nat) (vws : List (Nat × Nat))
    (hb : b' < b) (h : checkMod2B a b vws = true) :
    evalB (1 <<< b') vws 0 = brentMaskNat a b' := by
  induction b with
  | zero => omega
  | succ k ih =>
    simp only [checkMod2B, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hbk : b' = k
    · subst hbk; exact h.1
    · exact ih (by omega) h.2

theorem checkMod2A_sound (a bLim a' : Nat) (ha : a' < a) (h : checkMod2A a bLim = true) :
    checkMod2B a' bLim (filterA (1 <<< a') uvwNat) = true := by
  induction a with
  | zero => omega
  | succ k ih =>
    simp only [checkMod2A, Bool.and_eq_true] at h
    by_cases hak : a' = k
    · subst hak; exact h.1
    · exact ih (by omega) h.2

theorem evalB_filterA_testBit (l : List (Nat × Nat × Nat)) (a b c acc : Nat) :
    bitInt (evalB (1 <<< b) (filterA (1 <<< a) l) acc) c =
    (bitInt acc c + listSum l (fun (u, v, w) => bitInt u a * bitInt v b * bitInt w c)) % 2 := by
  induction l generalizing acc with
  | nil =>
    simp only [filterA, evalB, listSum]
    unfold bitInt
    cases acc.testBit c <;> simp
  | cons uvw rest ih =>
    rcases uvw with ⟨u, v, w⟩
    simp only [filterA, listSum]
    rw [testBit_iff_and_shift u a]
    cases hu : u.testBit a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih acc]
      have hb0 : bitInt u a = 0 := by unfold bitInt; simp [hu]
      simp [hb0]
    · simp only [↓reduceIte, evalB]
      rw [testBit_iff_and_shift v b]
      cases hv : v.testBit b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih acc]
        have hb0 : bitInt v b = 0 := by unfold bitInt; simp [hv]
        simp [hb0]
      · simp only [↓reduceIte]
        rw [ih (acc ^^^ w)]
        have hba : bitInt u a = 1 := by unfold bitInt; simp [hu]
        have hbb : bitInt v b = 1 := by unfold bitInt; simp [hv]
        rw [hba, hbb, Int.one_mul, Int.one_mul]
        unfold bitInt
        rw [Nat.testBit_xor]
        cases acc.testBit c <;> cases w.testBit c <;> simp <;> omega

theorem evalC16Mask_bitInt_eq (a b c : Nat) :
    bitInt (evalC16Mask a b) c = evalRank1 U0 V0 W0 47 a b c % 2 := by
  have hEval := evalB_filterA_testBit uvwNat a b c 0
  have h0 : bitInt 0 c = 0 := by unfold bitInt; simp [Nat.zero_testBit]
  rw [h0, Int.zero_add] at hEval
  rw [evalRank1_eq_listSum, ← hEval]
  rfl

theorem brentMaskNat_bitInt (a b c : Nat) :
    bitInt (brentMaskNat a b) c = brent4x4 a b c := by
  unfold brentMaskNat brent4x4 bitInt
  by_cases h : a % 4 == b / 4
  · simp only [h, ↓reduceIte, testBit_one_shiftLeft]
    have hdiv : ((a / 4) * 4 + b % 4 = c) ↔ (a / 4 = c / 4 ∧ b % 4 = c % 4) := by omega
    by_cases h1 : (a / 4) * 4 + b % 4 = c
    · have h2 : a / 4 = c / 4 ∧ b % 4 = c % 4 := hdiv.mp h1
      have ha : (a / 4 == c / 4) = true := beq_iff_eq.mpr h2.1
      have hb : (b % 4 == c % 4) = true := beq_iff_eq.mpr h2.2
      simp [h1, ha, hb]
    · have h2 : ¬(a / 4 = c / 4 ∧ b % 4 = c % 4) := fun hm => h1 (hdiv.mpr hm)
      by_cases ha : a / 4 = c / 4
      · have hne : b % 4 ≠ c % 4 := fun hb => h2 ⟨ha, hb⟩
        have hbf : (b % 4 == c % 4) = false := beq_false_of_ne hne
        simp [h1, hbf]
      · have haf : (a / 4 == c / 4) = false := beq_false_of_ne ha
        simp [h1, haf]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
    simp

/-- All 4096 Brent equations hold modulo 2 for AlphaTensor 4x4x4 rank-47. -/
theorem alphatensor_r47_valid_mod2 :
    ∀ a b c : Nat, a < 16 → b < 16 → c < 16 →
      evalRank1 U0 V0 W0 47 a b c % 2 = brent4x4 a b c := by
  intro a b c ha hb _hc
  have hRow := checkMod2A_sound 16 16 a ha checkMod2_kernel
  have hEq := checkMod2B_sound a 16 b (filterA (1 <<< a) uvwNat) hb hRow
  rw [← evalC16Mask_bitInt_eq]
  change bitInt (evalB (1 <<< b) (filterA (1 <<< a) uvwNat) 0) c = brent4x4 a b c
  rw [hEq, brentMaskNat_bitInt]

-- Check 2: Support Bounds & E1 Parity Obstruction Mod 4

def yChunks2 : List (List (List (Nat × Nat × Nat))) := chunks4 (chunks4 yCoords)

theorem yBounds_kernel :
    yChunks2.all (fun c1 => c1.all (fun c2 => c2.all (fun p => p.1 < 16 && p.2.1 < 16 && p.2.2 < 16))) = true := by
  rfl

theorem yCoords_bounds : ∀ p ∈ yCoords, p.1 < 16 ∧ p.2.1 < 16 ∧ p.2.2 < 16 := by
  have hall : yCoords.all (fun p => p.1 < 16 && p.2.1 < 16 && p.2.2 < 16) = true := by
    have h1 := yBounds_kernel
    unfold yChunks2 at h1
    rw [all_chunks4, all_chunks4] at h1
    exact h1
  rw [List.all_eq_true] at hall
  intro p hp
  have := hall p hp
  simp_all

def evalTripleNat (a b c : Nat) : Int :=
  let ab := 1 <<< a
  let bb := 1 <<< b
  let cb := 1 <<< c
  listSum uvwNat (fun (u, v, w) =>
    if (u &&& ab) != 0 && (v &&& bb) != 0 && (w &&& cb) != 0 then 1 else 0)

theorem evalTripleNat_eq_evalRank1 (a b c : Nat) :
    evalTripleNat a b c = evalRank1 U0 V0 W0 47 a b c := by
  rw [evalRank1_eq_listSum]
  unfold evalTripleNat
  apply listSum_congr
  intro p _
  rcases p with ⟨u, v, w⟩
  dsimp only
  rw [testBit_iff_and_shift u a, testBit_iff_and_shift v b, testBit_iff_and_shift w c]
  unfold bitInt
  cases u.testBit a <;> cases v.testBit b <;> cases w.testBit c <;> simp

def sumYDiffChunked : Int :=
  listSum yChunks2 (fun c1 =>
    listSum c1 (fun c2 =>
      listSum c2 (fun (a, b, c) => brent4x4 a b c - evalTripleNat a b c)))

theorem e1_kernel : sumYDiffChunked % 4 = 2 := by rfl

theorem yCoords_e1_mod4 :
    (listSum yCoords (fun p => brent4x4 p.1 p.2.1 p.2.2 - evalRank1 U0 V0 W0 47 p.1 p.2.1 p.2.2)) % 4 = 2 := by
  have h1 : sumYDiffChunked = listSum yCoords (fun p => brent4x4 p.1 p.2.1 p.2.2 - evalRank1 U0 V0 W0 47 p.1 p.2.1 p.2.2) := by
    unfold sumYDiffChunked yChunks2
    rw [listSum_chunks4, listSum_chunks4]
    apply listSum_congr
    intro p _
    rcases p with ⟨a, b, c⟩
    dsimp only
    rw [evalTripleNat_eq_evalRank1]
  rw [← h1]
  exact e1_kernel

-- Check 3: Jacobian Contractions `y_min^T J_F2 == 0 (mod 2)`

def yBitChunks2 : List (List (List (Nat × Nat × Nat))) :=
  yChunks2.map (fun c1 => c1.map (fun c2 => c2.map (fun (a, b, c) => (1 <<< a, 1 <<< b, 1 <<< c))))

def jacStep (u v w : Nat) (p : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let hu := (u &&& p.1) != 0
  let hv := (v &&& p.2.1) != 0
  let hw := (w &&& p.2.2) != 0
  (if hv && hw then p.1 else 0,
   if hu && hw then p.2.1 else 0,
   if hu && hv then p.2.2 else 0)

def checkJacRowOn (chunks : List (List (List (Nat × Nat × Nat)))) (u v w : Nat) : Bool :=
  let res := listXor3 chunks (fun c1 =>
    listXor3 c1 (fun c2 =>
      listXor3 c2 (jacStep u v w)))
  res.1 == 0 && res.2.1 == 0 && res.2.2 == 0

def checkJacRow (u v w : Nat) : Bool :=
  checkJacRowOn yBitChunks2 u v w

theorem jac_kernel : uvwNat.all (fun (u, v, w) => checkJacRow u v w) = true := by rfl

theorem checkJacRowOn_sound (ys : List (Nat × Nat × Nat)) (u v w : Nat)
    (h : checkJacRowOn ((chunks4 (chunks4 ys)).map (fun c1 => c1.map (fun c2 => c2.map (fun (a, b, c) => (1 <<< a, 1 <<< b, 1 <<< c))))) u v w = true) :
    listXor3 ys (fun (a, b, c) => jacStep u v w (1 <<< a, 1 <<< b, 1 <<< c)) = (0, 0, 0) := by
  unfold checkJacRowOn at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have h1 := listXor3_map (chunks4 (chunks4 ys))
    (fun c1 => c1.map (fun c2 => c2.map (fun (a, b, c) => (1 <<< a, 1 <<< b, 1 <<< c))))
    (fun c1 => listXor3 c1 (fun c2 => listXor3 c2 (jacStep u v w)))
  have h2 : listXor3 (chunks4 (chunks4 ys))
      (fun c1 => listXor3 (c1.map (fun c2 => c2.map (fun (a, b, c) => (1 <<< a, 1 <<< b, 1 <<< c))))
        (fun c2 => listXor3 c2 (jacStep u v w))) =
      listXor3 ys (fun (a, b, c) => jacStep u v w (1 <<< a, 1 <<< b, 1 <<< c)) := by
    have hstep1 : (fun c1 : List (List (Nat × Nat × Nat)) =>
        listXor3 (c1.map (fun c2 => c2.map (fun (a, b, c) => (1 <<< a, 1 <<< b, 1 <<< c))))
          (fun c2 => listXor3 c2 (jacStep u v w))) =
        (fun c1 => listXor3 c1 (fun c2 =>
          listXor3 c2 (fun (a, b, c) => jacStep u v w (1 <<< a, 1 <<< b, 1 <<< c)))) := by
      funext c1
      rw [listXor3_map]
      congr 1
      funext c2
      exact listXor3_map c2 (fun (a, b, c) => (1 <<< a, 1 <<< b, 1 <<< c)) (jacStep u v w)
    rw [hstep1, listXor3_chunks4, listXor3_chunks4]
  rw [h1, h2] at h
  ext <;> simp [h]

theorem xor3_zero_implies_mod2 (ys : List (Nat × Nat × Nat)) (u v w : Nat)
    (h0 : listXor3 ys (fun (a, b, c) => jacStep u v w (1 <<< a, 1 <<< b, 1 <<< c)) = (0, 0, 0)) :
    (∀ a, listSum ys (fun p => if p.1 == a then bitInt v p.2.1 * bitInt w p.2.2 else 0) % 2 = 0) ∧
    (∀ b, listSum ys (fun p => if p.2.1 == b then bitInt u p.1 * bitInt w p.2.2 else 0) % 2 = 0) ∧
    (∀ c, listSum ys (fun p => if p.2.2 == c then bitInt u p.1 * bitInt v p.2.1 else 0) % 2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have hf := congrArg Prod.fst h0
    simp only at hf
    rw [listXor3_fst] at hf
    have hb := bitInt_listXor_eq_listSum ys (fun p => v.testBit p.2.1 && w.testBit p.2.2) Prod.fst a
    have hEqXor : (fun (p : Nat × Nat × Nat) =>
        (jacStep u v w (1 <<< p.1, 1 <<< p.2.1, 1 <<< p.2.2)).1) =
        (fun p => if v.testBit p.2.1 && w.testBit p.2.2 then 1 <<< p.1 else 0) := by
      funext ⟨pa, pb, pc⟩
      simp only [jacStep, testBit_iff_and_shift]
    rw [hEqXor] at hf
    rw [hf] at hb
    have hz : bitInt 0 a = 0 := by unfold bitInt; simp [Nat.zero_testBit]
    rw [hz] at hb
    have hJacEq : listSum ys (fun p => if p.1 == a then bitInt v p.2.1 * bitInt w p.2.2 else 0) =
        listSum ys (fun p => if p.1 == a then (if v.testBit p.2.1 && w.testBit p.2.2 then (1 : Int) else 0) else 0) := by
      apply listSum_congr
      intro ⟨pa, pb, pc⟩ _
      dsimp only
      by_cases hpa : pa = a
      · subst hpa
        unfold bitInt
        cases v.testBit pb <;> cases w.testBit pc <;> simp
      · have hne : (pa == a) = false := beq_false_of_ne hpa
        simp [hne]
    rw [hJacEq, ← hb]
  · intro b
    have hf := congrArg (fun p => p.2.1) h0
    simp only at hf
    rw [listXor3_snd_fst] at hf
    have hb := bitInt_listXor_eq_listSum ys (fun p => u.testBit p.1 && w.testBit p.2.2) (fun p => p.2.1) b
    have hEqXor : (fun (p : Nat × Nat × Nat) =>
        (jacStep u v w (1 <<< p.1, 1 <<< p.2.1, 1 <<< p.2.2)).2.1) =
        (fun p => if u.testBit p.1 && w.testBit p.2.2 then 1 <<< p.2.1 else 0) := by
      funext ⟨pa, pb, pc⟩
      simp only [jacStep, testBit_iff_and_shift]
    rw [hEqXor] at hf
    rw [hf] at hb
    have hz : bitInt 0 b = 0 := by unfold bitInt; simp [Nat.zero_testBit]
    rw [hz] at hb
    have hJacEq : listSum ys (fun p => if p.2.1 == b then bitInt u p.1 * bitInt w p.2.2 else 0) =
        listSum ys (fun p => if p.2.1 == b then (if u.testBit p.1 && w.testBit p.2.2 then (1 : Int) else 0) else 0) := by
      apply listSum_congr
      intro ⟨pa, pb, pc⟩ _
      dsimp only
      by_cases hpb : pb = b
      · subst hpb
        unfold bitInt
        cases u.testBit pa <;> cases w.testBit pc <;> simp
      · have hne : (pb == b) = false := beq_false_of_ne hpb
        simp [hne]
    rw [hJacEq, ← hb]
  · intro c
    have hf := congrArg (fun p => p.2.2) h0
    simp only at hf
    rw [listXor3_snd_snd] at hf
    have hb := bitInt_listXor_eq_listSum ys (fun p => u.testBit p.1 && v.testBit p.2.1) (fun p => p.2.2) c
    have hEqXor : (fun (p : Nat × Nat × Nat) =>
        (jacStep u v w (1 <<< p.1, 1 <<< p.2.1, 1 <<< p.2.2)).2.2) =
        (fun p => if u.testBit p.1 && v.testBit p.2.1 then 1 <<< p.2.2 else 0) := by
      funext ⟨pa, pb, pc⟩
      simp only [jacStep, testBit_iff_and_shift]
    rw [hEqXor] at hf
    rw [hf] at hb
    have hz : bitInt 0 c = 0 := by unfold bitInt; simp [Nat.zero_testBit]
    rw [hz] at hb
    have hJacEq : listSum ys (fun p => if p.2.2 == c then bitInt u p.1 * bitInt v p.2.1 else 0) =
        listSum ys (fun p => if p.2.2 == c then (if u.testBit p.1 && v.testBit p.2.1 then (1 : Int) else 0) else 0) := by
      apply listSum_congr
      intro ⟨pa, pb, pc⟩ _
      dsimp only
      by_cases hpc : pc = c
      · subst hpc
        unfold bitInt
        cases u.testBit pa <;> cases v.testBit pb <;> simp
      · have hne : (pc == c) = false := beq_false_of_ne hpc
        simp [hne]
    rw [hJacEq, ← hb]

theorem yCoords_jac_mod2 :
    (∀ r a, r < 47 → a < 16 → jacU V0 W0 yCoords r a % 2 = 0) ∧
    (∀ r b, r < 47 → b < 16 → jacV U0 W0 yCoords r b % 2 = 0) ∧
    (∀ r c, r < 47 → c < 16 → jacW U0 V0 yCoords r c % 2 = 0) := by
  have hall : ∀ p ∈ uvwNat, checkJacRow p.1 p.2.1 p.2.2 = true := by
    have h := jac_kernel
    rw [List.all_eq_true] at h
    exact h
  have hRow : ∀ r, r < 47 →
      (∀ a, jacU V0 W0 yCoords r a % 2 = 0) ∧
      (∀ b, jacV U0 W0 yCoords r b % 2 = 0) ∧
      (∀ c, jacW U0 V0 yCoords r c % 2 = 0) := by
    intro r hr
    have hmem : (((uMasks.toList[r]?).getD 0).toNat,
                 ((vMasks.toList[r]?).getD 0).toNat,
                 ((wMasks.toList[r]?).getD 0).toNat) ∈ uvwNat := by
      unfold uvwNat
      exact mem_zip3_of_lt uMasks.toList vMasks.toList wMasks.toList r
        (by rw [uMasks_len, vMasks_len]) (by rw [vMasks_len, wMasks_len]) (by rw [uMasks_len]; exact hr)
    have hck : checkJacRow _ _ _ = true := hall _ hmem
    exact xor3_zero_implies_mod2 yCoords _ _ _ (checkJacRowOn_sound yCoords _ _ _ hck)
  refine ⟨fun r a hr _ => (hRow r hr).1 a, fun r b hr _ => (hRow r hr).2.1 b, fun r c hr _ => (hRow r hr).2.2 c⟩

-- ============================================================================
-- Section 4: Final Concrete Obstruction Theorems & Axiom Verification
-- ============================================================================

/-- No integer decomposition `(U, V, W)` congruent to `(U0, V0, W0)` mod 2
    can compute 4x4 matrix multiplication modulo 4 or over `Int`. -/
theorem alphatensor_r47_no_mod4_or_Z_lift
    (U V W : Nat → Nat → Int)
    (hU : ∀ r a, r < 47 → a < 16 → U r a % 2 = U0 r a)
    (hV : ∀ r b, r < 47 → b < 16 → V r b % 2 = V0 r b)
    (hW : ∀ r c, r < 47 → c < 16 → W r c % 2 = W0 r c) :
    (¬ ∀ a b c, a < 16 → b < 16 → c < 16 →
        evalRank1 U V W 47 a b c % 4 = brent4x4 a b c % 4) ∧
    (¬ ∀ a b c, a < 16 → b < 16 → c < 16 →
        evalRank1 U V W 47 a b c = brent4x4 a b c) := by
  have ⟨hJU, hJV, hJW⟩ := yCoords_jac_mod2
  have hNoMod4 : ¬ ∀ a b c, a < 16 → b < 16 → c < 16 →
      evalRank1 U V W 47 a b c % 4 = brent4x4 a b c % 4 := by
    intro hLift
    exact mod4_bilinear_obstruction 47 U0 V0 W0 U V W yCoords yCoords_bounds
      (fun r a _ _ => bitInt_zero_or_one _ a)
      (fun r b _ _ => bitInt_zero_or_one _ b)
      (fun r c _ _ => bitInt_zero_or_one _ c)
      hU hV hW hJU hJV hJW yCoords_e1_mod4 hLift
  refine ⟨hNoMod4, ?_⟩
  intro hExact
  exact int_bilinear_obstruction 47 U0 V0 W0 U V W yCoords yCoords_bounds
    (fun r a _ _ => bitInt_zero_or_one _ a)
    (fun r b _ _ => bitInt_zero_or_one _ b)
    (fun r c _ _ => bitInt_zero_or_one _ c)
    hU hV hW hJU hJV hJW yCoords_e1_mod4 hExact

#print axioms mod4_bilinear_obstruction
#print axioms alphatensor_r47_valid_mod2
#print axioms alphatensor_r47_no_mod4_or_Z_lift
