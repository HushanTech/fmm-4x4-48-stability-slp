/-!
Formal Verification of 2-Adic Balancing, Multilinear Tucker Projections,
the `4x4x4` `2*G_0` Slice-Space Rank-1 Obstruction, and the `8x8x8`
`[R, 8, d >= 4]` Binary Griesmer Lower Bound (`rank_F2(T_8) >= 12`).

Standalone Lean 4.36.0 (`Init` only: no Mathlib, no `.lake`/`.olean`,
`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

Structure:
1. Generic Sums, Bitwise Bridges, and SWAR Packing Infrastructure.
2. General Theorems (2a): Dyadic Scalar Balancing Invariance & 2-Adic Deficit Lower Bound.
3. General Theorems (2b): Multilinear Tucker Projection Rank Lemma (`Int` and `Zmod2`).
4. Concrete Data Block (`gen_dyadic_lean.py` from frozen/r01/r03 JSONs).
5. Concrete Kernel-Checked Instantiations (2c):
   - `dumas_4x4x4_r48_Q.json`: `k_max = 3`, `8 * sum = 8 * brent4x4` across all 4096 entries,
     and top 8 `k_r=3` primitives `[8,11,18,21,24,27,31,34]` vanish identically mod 2.
   - `dumas_4x4x4_r48_degroot_min_adds_Q.json`: 32 `k_r=0` integer terms + 16 `k_r=2` terms
     summing to exact integer tensor `T_res16` and `brent4x4` across all 4096 entries.
6. Concrete `4x4x4` `2*G_0 mod 2` Slice-Space Rank-1 Obstruction (2d):
   - Tucker projection `2*G_0 -> 4x4x4`, slice independence, `<= 1` rank-1 matrix in span,
     and `no_F2_rank4_decomp_2G0`, yielding `rank_F2(2*G_0 mod 2) >= 5` and `rank_Z(2*G_0) >= 5`.
7. Concrete `8x8x8` `T_8 = T_res16 mod 2` Rank `>= 4` Slices & Griesmer Bound (2e):
   - Tucker projection `T_res16 -> T_8`, explicit `4x4` invertible `F2` minor for all 255
     nonzero slice masks `m in 1..255`, general minor -> Hamming weight `>= 4` lemma,
     general `F2` Griesmer theorem (`R >= 12`), concluding `rank_F2(T_8) >= 12`,
     `rank_F2(T_res16) >= 12`, and `rank_Z(T_res16) >= 12`.
-/

-- ============================================================================
-- Section 1: Generic Sums, Bitwise Bridges & SWAR Packing Infrastructure
-- ============================================================================

/-- Brent tensor entry for 4x4 matrix multiplication (`A * B = C`). -/
def brent4x4 (a b c : Nat) : Int :=
  if a / 4 == c / 4 && a % 4 == b / 4 && b % 4 == c % 4 then 1 else 0

/-- Finite `Int` sum `∑_{i=0}^{n-1} f i`. -/
def sumRange (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

/-- Finite `Nat` sum `∑_{i=0}^{n-1} f i`. -/
def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumNat k f + f k

/-- `Int` sum over a list `l`. -/
def listSum {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => f x + listSum xs f

/-- Boolean predicate count over a list `l`. -/
def listCount {α : Type} (l : List α) (f : α → Bool) : Nat :=
  match l with
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + listCount xs f

/-- `Nat` XOR over a list `l`. -/
def listXor {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x ^^^ listXor xs f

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

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange]; rw [ih]; omega

theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange]; rw [ih]; omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange]; rw [ih, Int.mul_add]

theorem sumRange_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange]; rw [ih, Int.add_mul]

theorem sumRange_mul_sumRange (n m : Nat) (f g : Nat → Int) :
    sumRange n f * sumRange m g =
    sumRange n (fun i => sumRange m (fun j => f i * g j)) := by
  rw [← sumRange_mul_right]
  exact sumRange_congr n (fun i => f i * sumRange m g)
    (fun i => sumRange m (fun j => f i * g j))
    (fun i _ => (sumRange_mul_left m (f i) g).symm)

theorem sumRange_comm (n m : Nat) (f : Nat → Nat → Int) :
    sumRange n (fun i => sumRange m (fun j => f i j)) =
    sumRange m (fun j => sumRange n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumRange]
    exact (sumRange_zero m).symm
  | succ k ih =>
    simp only [sumRange]
    rw [ih, ← sumRange_add]

theorem sumRange_mod2_zero (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → f i % 2 = 0) :
    sumRange n f % 2 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    have hk := h k (by omega)
    have ihk := ih (fun i hi => h i (by omega))
    omega

theorem sumRange_mod2_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i % 2 = g i % 2) :
    sumRange n f % 2 = sumRange n g % 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    have hk := h k (by omega)
    have ihk := ih (fun i hi => h i (by omega))
    omega

theorem sumRange_ite_single (n r0 : Nat) (hr0 : r0 < n) (f : Nat → Int) :
    sumRange n (fun r => if r == r0 then f r else 0) = f r0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumRange]
    by_cases h : k = r0
    · subst h
      have hz : ∀ m, m ≤ k → sumRange m (fun r => if r == k then f r else 0) = 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ j ihj =>
          simp only [sumRange]
          rw [ihj (by omega)]
          have hne : (j == k) = false := beq_false_of_ne (by omega)
          simp [hne]
      rw [hz k (Nat.le_refl k)]
      simp
    · have hk : r0 < k := by omega
      rw [ih hk]
      have hne : (k == r0) = false := beq_false_of_ne h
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
  | nil => rfl
  | cons x xs ih => simp only [listSum]; rw [ih]; omega

theorem listSum_eq_zero {α : Type} (l : List α) (f : α → Int) (h : ∀ x ∈ l, f x = 0) :
    listSum l f = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listSum, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem listSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    listSum (l.map g) f = listSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listSum]; rw [ih]

theorem listSum_range_eq_sumRange (n : Nat) (f : Nat → Int) :
    listSum (List.range n) f = sumRange n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ]
    have hApp : ∀ (xs ys : List Nat), listSum (xs ++ ys) f = listSum xs f + listSum ys f := by
      intro xs ys
      induction xs with
      | nil => simp [listSum]
      | cons z zs ihz => simp only [List.cons_append, listSum]; rw [ihz]; omega
    rw [hApp, ih]
    simp [listSum, sumRange]

theorem sumRange_filter_split (n : Nat) (p : Nat → Bool) (f : Nat → Int) :
    sumRange n (fun r => if p r then f r else 0) =
    listSum ((List.range n).filter p) f := by
  rw [← listSum_range_eq_sumRange]
  have hFilt : ∀ (xs : List Nat),
      listSum xs (fun r => if p r then f r else 0) = listSum (xs.filter p) f := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [listSum, List.filter_cons]
      by_cases hx : p x
      · simp [hx, listSum, ih]
      · simp [hx, ih]
  exact hFilt (List.range n)

theorem listSum_mod2_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ p ∈ l, f p % 2 = g p % 2) :
    listSum l f % 2 = listSum l g % 2 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum]
    have hx := h x (by simp)
    have ihx := ih (fun p hp => h p (by simp [hp]))
    omega

theorem sumNat_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat]; rw [ih]; omega

theorem sumNat_mul_left (n c : Nat) (f : Nat → Nat) :
    c * sumNat n f = sumNat n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, Nat.mul_add]; rw [ih]

def bitInt (m i : Nat) : Int := if m.testBit i then 1 else 0

theorem bitInt_zero_or_one (m i : Nat) : bitInt m i = 0 ∨ bitInt m i = 1 := by
  unfold bitInt; cases m.testBit i <;> simp

theorem testBit_one_shiftLeft (i j : Nat) : (1 <<< i).testBit j = decide (i = j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hij : i = j
  · subst hij; simp [Nat.sub_self, Nat.testBit_zero]
  · by_cases hle : i ≤ j
    · have hsub : j - i = (j - i - 1) + 1 := by omega
      rw [hsub, Nat.testBit_succ]; simp [Nat.zero_testBit, hij]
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

theorem nat_xor_eq_zero_iff (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun x => x.testBit i) h
    rw [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · intro h
    subst h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> rfl

theorem nat_xor_lt_pow2 (k a b : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a ^^^ b < 2 ^ k := by
  induction k generalizing a b with
  | zero => simp at ha hb; subst ha hb; decide
  | succ j ih =>
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, ← Nat.testBit_succ a i, ← Nat.testBit_succ b i,
          ← Nat.testBit_succ (a ^^^ b) i, Nat.testBit_xor]
    have hmod : (a ^^^ b) % 2 < 2 := Nat.mod_lt _ (by omega)
    have h1 := ih (a / 2) (b / 2) (by omega) (by omega)
    omega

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

theorem bitInt_listXor_mask {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    bitInt (listXor l f) c = (listSum l (fun x => bitInt (f x) c)) % 2 := by
  induction l with
  | nil => simp [listXor, listSum, bitInt, Nat.zero_testBit]
  | cons x xs ih =>
    simp only [listXor, listSum]
    unfold bitInt at ih ⊢
    rw [Nat.testBit_xor]
    cases hx : (f x).testBit c <;> cases hxs : (listXor xs f).testBit c <;> rw [hxs] at ih
    · change (0 : Int) = (0 + listSum xs _) % 2; change (0 : Int) = listSum xs _ % 2 at ih; omega
    · change (1 : Int) = (0 + listSum xs _) % 2; change (1 : Int) = listSum xs _ % 2 at ih; omega
    · change (1 : Int) = (1 + listSum xs _) % 2; change (0 : Int) = listSum xs _ % 2 at ih; omega
    · change (0 : Int) = (1 + listSum xs _) % 2; change (1 : Int) = listSum xs _ % 2 at ih; omega

theorem testBit_lt_pow2_false (x r : Nat) (hx : x < 2 ^ r) : x.testBit r = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : x / 2 ^ r = 0 := Nat.div_eq_of_lt hx
  simp [hdiv]

theorem mul_mod2_eq (x y : Int) : (x * y) % 2 = ((x % 2) * (y % 2)) % 2 := by
  have ex : x = 2 * (x / 2) + x % 2 := by omega
  have ey : y = 2 * (y / 2) + y % 2 := by omega
  conv => lhs; rw [ex, ey]
  simp only [Int.add_mul, Int.mul_add]
  have h1 : 2 * (x / 2) * (2 * (y / 2)) = 2 * ((x / 2) * (2 * (y / 2))) := Int.mul_assoc 2 _ _
  have h2 : 2 * (x / 2) * (y % 2) = 2 * ((x / 2) * (y % 2)) := Int.mul_assoc 2 _ _
  have h3 : (x % 2) * (2 * (y / 2)) = 2 * ((x % 2) * (y / 2)) := Int.mul_left_comm (x % 2) 2 (y / 2)
  rw [h1, h2, h3]
  omega

theorem mul_mod2_congr (x1 x2 y1 y2 : Int) (hx : x1 % 2 = x2 % 2) (hy : y1 % 2 = y2 % 2) :
    (x1 * y1) % 2 = (x2 * y2) % 2 := by
  rw [mul_mod2_eq x1 y1, mul_mod2_eq x2 y2, hx, hy]

theorem mul3_mod2_congr (x1 x2 y1 y2 z1 z2 : Int)
    (hx : x1 % 2 = x2 % 2) (hy : y1 % 2 = y2 % 2) (hz : z1 % 2 = z2 % 2) :
    (x1 * y1 * z1) % 2 = (x2 * y2 * z2) % 2 :=
  mul_mod2_congr _ _ z1 z2 (mul_mod2_congr x1 x2 y1 y2 hx hy) hz

-- SWAR 2-bit and 16-bit lane packing

theorem sumNat_lt_base (B : Nat) (hB : 0 < B) (k : Nat) (f : Nat → Nat)
    (hf : ∀ c, c < k → f c < B) :
    sumNat k (fun c => f c * B ^ c) < B ^ k := by
  induction k with
  | zero => simp [sumNat]
  | succ j ih =>
    simp only [sumNat, Nat.pow_succ]
    have h1 := ih (fun c hc => hf c (by omega))
    have h2 := hf j (Nat.lt_succ_self j)
    have hpow : 0 < B ^ j := Nat.pow_pos hB
    have hle : f j + 1 ≤ B := h2
    calc sumNat j (fun c => f c * B ^ c) + f j * B ^ j
        < B ^ j + f j * B ^ j := by omega
      _ = (f j + 1) * B ^ j := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ B * B ^ j := Nat.mul_le_mul_right (B ^ j) hle
      _ = B ^ j * B := Nat.mul_comm _ _

theorem pack_unique (B k : Nat) (hB : 0 < B) (f g : Nat → Nat)
    (hf : ∀ c, c < k → f c < B) (hg : ∀ c, c < k → g c < B)
    (heq : sumNat k (fun c => f c * B ^ c) = sumNat k (fun c => g c * B ^ c)) :
    ∀ c, c < k → f c = g c := by
  induction k with
  | zero => intro c hc; omega
  | succ j ih =>
    simp only [sumNat] at heq
    have hsf := sumNat_lt_base B hB j f (fun c hc => hf c (by omega))
    have hsg := sumNat_lt_base B hB j g (fun c hc => hg c (by omega))
    have hfk : f j = g j := by
      by_cases hlt : f j < g j
      · have hle : f j + 1 ≤ g j := hlt
        have h1 : sumNat j (fun c => f c * B ^ c) + f j * B ^ j < (f j + 1) * B ^ j := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]; omega
        have h2 : (f j + 1) * B ^ j ≤ g j * B ^ j := Nat.mul_le_mul_right (B ^ j) hle
        omega
      · by_cases hgt : g j < f j
        · have hle : g j + 1 ≤ f j := hgt
          have h1 : sumNat j (fun c => g c * B ^ c) + g j * B ^ j < (g j + 1) * B ^ j := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]; omega
          have h2 : (g j + 1) * B ^ j ≤ f j * B ^ j := Nat.mul_le_mul_right (B ^ j) hle
          omega
        · omega
    intro c hc
    by_cases hcj : c = j
    · subst hcj; exact hfk
    · apply ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega)) _ c (by omega)
      rw [hfk] at heq
      omega

structure PackedRow where
  uPos : Nat
  uNeg : Nat
  vPos : Nat
  vNeg : Nat
  wPos : Nat
  wNeg : Nat
deriving DecidableEq, Repr

def zeroPackedRow : PackedRow := ⟨0, 0, 0, 0, 0, 0⟩

def unpack2 (x i : Nat) : Nat := (x >>> (2 * i)) &&& 3
def unpack16 (x c : Nat) : Nat := (x >>> (16 * c)) &&& 65535
def pack16 (f : Nat → Nat) : Nat := sumNat 16 (fun c => f c * 2 ^ (16 * c))

def rowU (row : PackedRow) (a : Nat) : Int := (unpack2 row.uPos a : Int) - (unpack2 row.uNeg a : Int)
def rowV (row : PackedRow) (b : Nat) : Int := (unpack2 row.vPos b : Int) - (unpack2 row.vNeg b : Int)
def rowW (row : PackedRow) (c : Nat) : Int := (unpack16 row.wPos c : Int) - (unpack16 row.wNeg c : Int)

theorem pack16_add (f g : Nat → Nat) :
    pack16 (fun c => f c + g c) = pack16 f + pack16 g := by
  unfold pack16
  rw [← sumNat_add]
  apply sumNat_congr
  intro c _
  rw [Nat.add_mul]

theorem pack16_mul (k : Nat) (f : Nat → Nat) :
    k * pack16 f = pack16 (fun c => k * f c) := by
  unfold pack16
  rw [sumNat_mul_left]
  apply sumNat_congr
  intro c _
  rw [Nat.mul_assoc]

theorem pack16_inj (f g : Nat → Nat)
    (hf : ∀ c, c < 16 → f c < 65536) (hg : ∀ c, c < 16 → g c < 65536)
    (heq : pack16 f = pack16 g) : ∀ c, c < 16 → f c = g c := by
  have hpow : ∀ c, 2 ^ (16 * c) = (2 ^ 16) ^ c := fun c => by rw [Nat.pow_mul]
  unfold pack16 at heq
  have e1 : sumNat 16 (fun c => f c * (2 ^ 16) ^ c) = sumNat 16 (fun c => f c * 2 ^ (16 * c)) :=
    sumNat_congr 16 _ _ (fun c _ => by rw [hpow])
  have e2 : sumNat 16 (fun c => g c * (2 ^ 16) ^ c) = sumNat 16 (fun c => g c * 2 ^ (16 * c)) :=
    sumNat_congr 16 _ _ (fun c _ => by rw [hpow])
  exact pack_unique (2 ^ 16) 16 (by decide) f g hf hg (by rw [e1, e2, heq])

def isPacked16 (bound x : Nat) (f : Nat → Nat) : Prop :=
  (∀ c, c < 16 → f c < bound) ∧ x = pack16 f

def all16 (p : Nat → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 => p k && go k
  go 16

theorem all16_sound (p : Nat → Bool) (h : all16 p = true) :
    ∀ c, c < 16 → p c = true := by
  have hgo : ∀ n, all16.go p n = true → ∀ c, c < n → p c = true := by
    intro n hn
    induction n with
    | zero => intro c hc; omega
    | succ k ih =>
      simp only [all16.go, Bool.and_eq_true] at hn
      intro c hc
      by_cases hck : c = k
      · subst hck; exact hn.1
      · exact ih hn.2 c (by omega)
  exact hgo 16 h

def allN (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && allN k p

theorem allN_sound (n : Nat) (p : Nat → Bool) (h : allN n p = true) :
    ∀ c, c < n → p c = true := by
  induction n with
  | zero => intro c hc; omega
  | succ k ih =>
    simp only [allN, Bool.and_eq_true] at h
    intro c hc
    by_cases hck : c = k
    · subst hck; exact h.1
    · exact ih h.2 c (by omega)

theorem allN_iff (n : Nat) (p : Nat → Bool) :
    allN n p = true ↔ ∀ c, c < n → p c = true := by
  constructor
  · exact allN_sound n p
  · intro h
    induction n with
    | zero => rfl
    | succ k ih => simp [allN, h k (by omega), ih (fun c hc => h c (by omega))]

def rowValid16 (row : PackedRow) : Bool :=
  (row.wPos == pack16 (unpack16 row.wPos)) &&
  (row.wNeg == pack16 (unpack16 row.wNeg)) &&
  all16 (fun c => unpack16 row.wPos c ≤ 8 && unpack16 row.wNeg c ≤ 8)

theorem rowValid16_sound (row : PackedRow) (h : rowValid16 row = true) :
    isPacked16 9 row.wPos (unpack16 row.wPos) ∧
    isPacked16 9 row.wNeg (unpack16 row.wNeg) := by
  simp only [rowValid16, Bool.and_eq_true, beq_iff_eq] at h
  have hall := all16_sound _ h.2
  refine ⟨⟨fun c hc => by have := hall c hc; simp at this; omega, h.1.1⟩,
          ⟨fun c hc => by have := hall c hc; simp at this; omega, h.1.2⟩⟩

def pairValid16 (bound : Nat) (p : Nat × Nat) : Bool :=
  (p.1 == pack16 (unpack16 p.1)) &&
  (p.2 == pack16 (unpack16 p.2)) &&
  all16 (fun c => unpack16 p.1 c < bound && unpack16 p.2 c < bound)

theorem pairValid16_sound (bound : Nat) (p : Nat × Nat) (h : pairValid16 bound p = true) :
    isPacked16 bound p.1 (unpack16 p.1) ∧ isPacked16 bound p.2 (unpack16 p.2) := by
  simp only [pairValid16, Bool.and_eq_true, beq_iff_eq] at h
  have hall := all16_sound _ h.2
  refine ⟨⟨fun c hc => by have := hall c hc; simp at this; exact this.1, h.1.1⟩,
          ⟨fun c hc => by have := hall c hc; simp at this; exact this.2, h.1.2⟩⟩

def filterA (a : Nat) : List PackedRow → List (Nat × Nat × Nat × Nat × Nat × Nat)
  | [] => []
  | row :: rest =>
    let uap := unpack2 row.uPos a
    let uan := unpack2 row.uNeg a
    if uap == 0 && uan == 0 then filterA a rest
    else (uap, uan, row.vPos, row.vNeg, row.wPos, row.wNeg) :: filterA a rest

def accumB (b : Nat) (rows : List (Nat × Nat × Nat × Nat × Nat × Nat)) (accP accN : Nat) : Nat × Nat :=
  match rows with
  | [] => (accP, accN)
  | (uap, uan, vp, vn, wp, wn) :: rest =>
    let vbp := unpack2 vp b
    let vbn := unpack2 vn b
    if vbp == 0 && vbn == 0 then accumB b rest accP accN
    else
      let pCoeff := uap * vbp + uan * vbn
      let nCoeff := uap * vbn + uan * vbp
      accumB b rest (accP + pCoeff * wp + nCoeff * wn) (accN + pCoeff * wn + nCoeff * wp)

def evalRowPacked (a b c : Nat) (row : PackedRow) : Int :=
  rowU row a * rowV row b * rowW row c

theorem unpack2_lt4 (x i : Nat) : unpack2 x i < 4 := by
  unfold unpack2
  have h1 := Nat.and_le_right (n := x >>> (2 * i)) (m := 3)
  omega

theorem accumB_spec (a b : Nat) (rows : List PackedRow)
    (hValid : ∀ row ∈ rows, rowValid16 row = true)
    (bP bN : Nat) (accP accN : Nat) (fP fN : Nat → Nat)
    (hfP : isPacked16 bP accP fP) (hfN : isPacked16 bN accN fN) :
    ∃ gP gN : Nat → Nat,
      (accumB b (filterA a rows) accP accN) = (pack16 gP, pack16 gN) ∧
      (∀ c, c < 16 → gP c < bP + 288 * rows.length) ∧
      (∀ c, c < 16 → gN c < bN + 288 * rows.length) ∧
      (∀ c, c < 16 →
        (gP c : Int) - (gN c : Int) =
        (fP c : Int) - (fN c : Int) + listSum rows (evalRowPacked a b c)) := by
  induction rows generalizing bP bN accP accN fP fN with
  | nil =>
    refine ⟨fP, fN, ?_, ?_, ?_, ?_⟩
    · simp [filterA, accumB, hfP.2, hfN.2]
    · intro c hc; simpa using hfP.1 c hc
    · intro c hc; simpa using hfN.1 c hc
    · intro c _; simp [listSum]
  | cons row rest ih =>
    have hRowV := rowValid16_sound row (hValid row (by simp))
    have hRestV : ∀ r ∈ rest, rowValid16 r = true := fun r hr => hValid r (by simp [hr])
    simp only [filterA]
    by_cases hua : unpack2 row.uPos a == 0 && unpack2 row.uNeg a == 0
    · simp only [hua, ↓reduceIte]
      have hua0 : unpack2 row.uPos a = 0 ∧ unpack2 row.uNeg a = 0 := by
        simp at hua; exact hua
      have hU0 : rowU row a = 0 := by unfold rowU; rw [hua0.1, hua0.2]; rfl
      obtain ⟨gP, gN, heq, hbP, hbN, hsum⟩ := ih hRestV bP bN accP accN fP fN hfP hfN
      refine ⟨gP, gN, heq, ?_, ?_, ?_⟩
      · intro c hc; have := hbP c hc; simp only [List.length_cons]; omega
      · intro c hc; have := hbN c hc; simp only [List.length_cons]; omega
      · intro c hc
        rw [hsum c hc]
        simp only [listSum, evalRowPacked, hU0, Int.zero_mul, Int.zero_add]
    · have huaf : (unpack2 row.uPos a == 0 && unpack2 row.uNeg a == 0) = false := by
        cases h1 : (unpack2 row.uPos a == 0) <;> cases h2 : (unpack2 row.uNeg a == 0) <;> simp_all
      simp only [huaf, Bool.false_eq_true, ↓reduceIte, accumB]
      by_cases hvb : unpack2 row.vPos b == 0 && unpack2 row.vNeg b == 0
      · simp only [hvb, ↓reduceIte]
        have hvb0 : unpack2 row.vPos b = 0 ∧ unpack2 row.vNeg b = 0 := by
          simp at hvb; exact hvb
        have hV0 : rowV row b = 0 := by unfold rowV; rw [hvb0.1, hvb0.2]; rfl
        obtain ⟨gP, gN, heq, hbP, hbN, hsum⟩ := ih hRestV bP bN accP accN fP fN hfP hfN
        refine ⟨gP, gN, heq, ?_, ?_, ?_⟩
        · intro c hc; have := hbP c hc; simp only [List.length_cons]; omega
        · intro c hc; have := hbN c hc; simp only [List.length_cons]; omega
        · intro c hc
          rw [hsum c hc]
          simp only [listSum, evalRowPacked, hV0, Int.mul_zero, Int.zero_mul, Int.zero_add]
      · have hvbf : (unpack2 row.vPos b == 0 && unpack2 row.vNeg b == 0) = false := by
          cases h1 : (unpack2 row.vPos b == 0) <;> cases h2 : (unpack2 row.vNeg b == 0) <;> simp_all
        simp only [hvbf, Bool.false_eq_true, ↓reduceIte]
        let uap := unpack2 row.uPos a
        let uan := unpack2 row.uNeg a
        let vbp := unpack2 row.vPos b
        let vbn := unpack2 row.vNeg b
        let pCoeff := uap * vbp + uan * vbn
        let nCoeff := uap * vbn + uan * vbp
        have huap : uap ≤ 3 := Nat.le_of_lt_succ (unpack2_lt4 row.uPos a)
        have huan : uan ≤ 3 := Nat.le_of_lt_succ (unpack2_lt4 row.uNeg a)
        have hvbp : vbp ≤ 3 := Nat.le_of_lt_succ (unpack2_lt4 row.vPos b)
        have hvbn : vbn ≤ 3 := Nat.le_of_lt_succ (unpack2_lt4 row.vNeg b)
        have hpLe : pCoeff ≤ 18 := by
          have h1 : uap * vbp ≤ 9 := Nat.mul_le_mul huap hvbp
          have h2 : uan * vbn ≤ 9 := Nat.mul_le_mul huan hvbn
          dsimp [pCoeff]; omega
        have hnLe : nCoeff ≤ 18 := by
          have h1 : uap * vbn ≤ 9 := Nat.mul_le_mul huap hvbn
          have h2 : uan * vbp ≤ 9 := Nat.mul_le_mul huan hvbp
          dsimp [nCoeff]; omega
        let fP' : Nat → Nat := fun c => fP c + pCoeff * unpack16 row.wPos c + nCoeff * unpack16 row.wNeg c
        let fN' : Nat → Nat := fun c => fN c + pCoeff * unpack16 row.wNeg c + nCoeff * unpack16 row.wPos c
        have haccP' : isPacked16 (bP + 288) (accP + pCoeff * row.wPos + nCoeff * row.wNeg) fP' := by
          refine ⟨?_, ?_⟩
          · intro c hc
            have hfc := hfP.1 c hc
            have hwp : unpack16 row.wPos c ≤ 8 := Nat.le_of_lt_succ (hRowV.1.1 c hc)
            have hwn : unpack16 row.wNeg c ≤ 8 := Nat.le_of_lt_succ (hRowV.2.1 c hc)
            have hpw : pCoeff * unpack16 row.wPos c ≤ 144 := Nat.mul_le_mul hpLe hwp
            have hnw : nCoeff * unpack16 row.wNeg c ≤ 144 := Nat.mul_le_mul hnLe hwn
            dsimp [fP']; omega
          · rw [hfP.2, hRowV.1.2, hRowV.2.2, pack16_mul, pack16_mul, ← pack16_add, ← pack16_add]
        have haccN' : isPacked16 (bN + 288) (accN + pCoeff * row.wNeg + nCoeff * row.wPos) fN' := by
          refine ⟨?_, ?_⟩
          · intro c hc
            have hfc := hfN.1 c hc
            have hwp : unpack16 row.wPos c ≤ 8 := Nat.le_of_lt_succ (hRowV.1.1 c hc)
            have hwn : unpack16 row.wNeg c ≤ 8 := Nat.le_of_lt_succ (hRowV.2.1 c hc)
            have hpw : pCoeff * unpack16 row.wNeg c ≤ 144 := Nat.mul_le_mul hpLe hwn
            have hnw : nCoeff * unpack16 row.wPos c ≤ 144 := Nat.mul_le_mul hnLe hwp
            dsimp [fN']; omega
          · rw [hfN.2, hRowV.1.2, hRowV.2.2, pack16_mul, pack16_mul, ← pack16_add, ← pack16_add]
        obtain ⟨gP, gN, heq, hbP, hbN, hsum⟩ := ih hRestV (bP + 288) (bN + 288)
          (accP + pCoeff * row.wPos + nCoeff * row.wNeg)
          (accN + pCoeff * row.wNeg + nCoeff * row.wPos)
          fP' fN' haccP' haccN'
        refine ⟨gP, gN, heq, ?_, ?_, ?_⟩
        · intro c hc; have := hbP c hc; simp only [List.length_cons]; omega
        · intro c hc; have := hbN c hc; simp only [List.length_cons]; omega
        · intro c hc
          rw [hsum c hc]
          simp only [listSum, evalRowPacked, rowU, rowV, rowW, fP', fN']
          have hDiff : ((fP c + pCoeff * unpack16 row.wPos c + nCoeff * unpack16 row.wNeg c : Nat) : Int) -
              ((fN c + pCoeff * unpack16 row.wNeg c + nCoeff * unpack16 row.wPos c : Nat) : Int) =
              ((fP c : Int) - (fN c : Int)) +
              ((uap : Int) - (uan : Int)) * ((vbp : Int) - (vbn : Int)) *
                ((unpack16 row.wPos c : Int) - (unpack16 row.wNeg c : Int)) := by
            dsimp [pCoeff, nCoeff]
            simp only [Int.sub_mul, Int.mul_sub, Int.add_mul]
            omega
          dsimp [uap, uan, vbp, vbn] at hDiff
          have hDiff' : (((fP c + pCoeff * unpack16 row.wPos c + nCoeff * unpack16 row.wNeg c : Nat) : Int) -
              ((fN c + pCoeff * unpack16 row.wNeg c + nCoeff * unpack16 row.wPos c : Nat) : Int)) =
              ((fP c : Int) - (fN c : Int)) +
              ((uap : Int) - (uan : Int)) * ((vbp : Int) - (vbn : Int)) *
                ((unpack16 row.wPos c : Int) - (unpack16 row.wNeg c : Int)) := hDiff
          rw [hDiff']
          omega

def checkBPacked (a : Nat) (frows : List (Nat × Nat × Nat × Nat × Nat × Nat))
    (target : Nat → Nat → Nat × Nat) : Nat → Bool
  | 0 => true
  | b + 1 =>
    let pn := accumB b frows 0 0
    let t := target a b
    (pn.1 + t.2 == pn.2 + t.1) && checkBPacked a frows target b

def checkAllPacked (rows : List PackedRow) (target : Nat → Nat → Nat × Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | a + 1 => checkBPacked a (filterA a rows) target 16 && go a
  go 16

theorem checkBPacked_sound (a bLim b : Nat) (rows : List PackedRow)
    (target : Nat → Nat → Nat × Nat)
    (hb : b < bLim)
    (hck : checkBPacked a (filterA a rows) target bLim = true) :
    let pn := accumB b (filterA a rows) 0 0
    let t := target a b
    pn.1 + t.2 = pn.2 + t.1 := by
  induction bLim with
  | zero => omega
  | succ k ih =>
    simp only [checkBPacked, Bool.and_eq_true, beq_iff_eq] at hck
    by_cases hbk : b = k
    · subst hbk; exact hck.1
    · exact ih (by omega) hck.2

theorem checkAllPacked_sound (rows : List PackedRow) (target : Nat → Nat → Nat × Nat)
    (hLen : rows.length ≤ 48)
    (hRows : rows.all rowValid16 = true)
    (hTarget : ∀ a b, a < 16 → b < 16 → pairValid16 64 (target a b) = true)
    (hCheck : checkAllPacked rows target = true) :
    ∀ a b c, a < 16 → b < 16 → c < 16 →
      listSum rows (evalRowPacked a b c) =
      (unpack16 (target a b).1 c : Int) - (unpack16 (target a b).2 c : Int) := by
  have hRowAll : ∀ row ∈ rows, rowValid16 row = true := by
    rw [List.all_eq_true] at hRows; exact hRows
  have hGo : ∀ aLim a, a < aLim → checkAllPacked.go rows target aLim = true →
      checkBPacked a (filterA a rows) target 16 = true := by
    intro aLim a ha hck
    induction aLim with
    | zero => omega
    | succ k ih =>
      simp only [checkAllPacked.go, Bool.and_eq_true] at hck
      by_cases hak : a = k
      · subst hak; exact hck.1
      · exact ih (by omega) hck.2
  intro a b c ha hb hc
  have hB := hGo 16 a ha hCheck
  have hAB := checkBPacked_sound a 16 b rows target hb hB
  have h0P : isPacked16 1 0 (fun _ => 0) := by
    refine ⟨fun _ _ => by dsimp; omega, ?_⟩
    unfold pack16
    have hz : ∀ n, sumNat n (fun c => 0 * 2 ^ (16 * c)) = 0 := fun n => by
      induction n with
      | zero => rfl
      | succ k ih => dsimp only [sumNat]; rw [ih, Nat.zero_mul]
    exact (hz 16).symm
  obtain ⟨gP, gN, heq, hbP, hbN, hsum⟩ := accumB_spec a b rows hRowAll 1 1 0 0 (fun _ => 0) (fun _ => 0) h0P h0P
  dsimp only at hAB
  rw [heq] at hAB
  have hT := pairValid16_sound 64 (target a b) (hTarget a b ha hb)
  have hPackedEq : pack16 (fun c => gP c + unpack16 (target a b).2 c) =
      pack16 (fun c => gN c + unpack16 (target a b).1 c) := by
    rw [pack16_add, pack16_add, ← hT.2.2, ← hT.1.2]
    exact hAB
  have hL : ∀ k, k < 16 → gP k + unpack16 (target a b).2 k < 65536 := by
    intro k hk; have := hbP k hk; have := hT.2.1 k hk; omega
  have hR : ∀ k, k < 16 → gN k + unpack16 (target a b).1 k < 65536 := by
    intro k hk; have := hbN k hk; have := hT.1.1 k hk; omega
  have hLane := pack16_inj _ _ hL hR hPackedEq c hc
  have hS := hsum c hc
  simp only [Int.ofNat_zero, Int.sub_zero, Int.zero_add] at hS
  omega

-- ============================================================================
-- Section 2: General Theorems (2a): Dyadic Balancing & 2-Adic Deficit Lower Bound
-- ============================================================================

def v2NatAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m =>
    if m == 0 then 0
    else if m % 2 == 0 then 1 + v2NatAux fuel (m / 2)
    else 0

def v2Nat (m : Nat) : Nat := v2NatAux m m

theorem v2NatAux_eq_of_le (fuel1 fuel2 m : Nat) (h1 : m ≤ fuel1) (h2 : m ≤ fuel2) :
    v2NatAux fuel1 m = v2NatAux fuel2 m := by
  induction fuel1 generalizing fuel2 m with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    cases fuel2 <;> simp [v2NatAux]
  | succ f1 ih =>
    cases fuel2 with
    | zero =>
      have hm : m = 0 := by omega
      subst hm; simp [v2NatAux]
    | succ f2 =>
      simp only [v2NatAux]
      by_cases hm : m = 0
      · subst hm; simp
      · have hmf : (m == 0) = false := beq_false_of_ne hm
        simp only [hmf, Bool.false_eq_true, ↓reduceIte]
        by_cases he : m % 2 = 0
        · have hef : (m % 2 == 0) = true := beq_iff_eq.mpr he
          simp only [hef, ↓reduceIte]
          rw [ih f2 (m / 2) (by omega) (by omega)]
        · have hef : (m % 2 == 0) = false := beq_false_of_ne he
          simp [hef]

theorem v2Nat_two_mul (m : Nat) (hm : m ≠ 0) : v2Nat (2 * m) = 1 + v2Nat m := by
  unfold v2Nat
  have h1 : 2 * m = (2 * m - 1) + 1 := by omega
  conv => lhs; rw [h1]; unfold v2NatAux; rw [← h1]
  have hne : (2 * m == 0) = false := beq_false_of_ne (by omega)
  have hev : ((2 * m) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
  rw [hne, hev]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hdiv : 2 * m / 2 = m := by omega
  rw [hdiv, v2NatAux_eq_of_le (2 * m - 1) m m (by omega) (Nat.le_refl m)]

theorem v2Nat_pow2_mul (k m : Nat) (hm : m ≠ 0) : v2Nat (2 ^ k * m) = k + v2Nat m := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm (2 ^ j * m) 2]
    have hpow : 0 < 2 ^ j := Nat.pow_pos (by omega)
    rw [v2Nat_two_mul _ (Nat.ne_of_gt (Nat.mul_pos hpow (Nat.pos_of_ne_zero hm))), ih]
    omega

def v2Int (x : Int) : Nat := v2Nat x.natAbs

theorem v2Int_pow2_mul (k : Nat) (x : Int) (hx : x ≠ 0) :
    v2Int (x * Int.ofNat (2 ^ k)) = v2Int x + k := by
  unfold v2Int
  rw [Int.natAbs_mul]
  change v2Nat (x.natAbs * 2 ^ k) = v2Nat x.natAbs + k
  rw [Nat.mul_comm, v2Nat_pow2_mul k x.natAbs (Int.natAbs_ne_zero.mpr hx)]
  omega

/-- Dyadic rational `num * 2^exp`. -/
structure DyRat where
  num : Int
  exp : Int
deriving DecidableEq, Repr

def DyRat.scalePow2 (s : Int) (x : DyRat) : DyRat := ⟨x.num, x.exp + s⟩
def DyRat.mul (x y : DyRat) : DyRat := ⟨x.num * y.num, x.exp + y.exp⟩

def DyRat.equiv (x y : DyRat) : Prop :=
  let m := min x.exp y.exp
  x.num * Int.ofNat (2 ^ (x.exp - m).toNat) = y.num * Int.ofNat (2 ^ (y.exp - m).toNat)

def DyRat.scaleToInt (M : Int) (x : DyRat) : Int :=
  x.num * Int.ofNat (2 ^ (M + x.exp).toNat)

def v2DyRat (x : DyRat) : Int := (v2Int x.num : Int) + x.exp

theorem v2DyRat_scalePow2 (a : Int) (x : DyRat) :
    v2DyRat (DyRat.scalePow2 a x) = v2DyRat x + a := by
  simp only [v2DyRat, DyRat.scalePow2]
  omega

theorem v2DyRat_equiv (x y : DyRat) (hx : x.num ≠ 0) (hy : y.num ≠ 0)
    (heq : DyRat.equiv x y) : v2DyRat x = v2DyRat y := by
  unfold DyRat.equiv at heq
  dsimp only at heq
  have hv := congrArg v2Int heq
  rw [v2Int_pow2_mul _ x.num hx, v2Int_pow2_mul _ y.num hy] at hv
  unfold v2DyRat
  have h1 : min x.exp y.exp ≤ x.exp := Int.min_le_left _ _
  have h2 : min x.exp y.exp ≤ y.exp := Int.min_le_right _ _
  omega

def vecValOpt (n : Nat) (f : Nat → DyRat) : Option Int :=
  match n with
  | 0 => none
  | k + 1 =>
    let cur := if (f k).num == 0 then none else some (v2DyRat (f k))
    match vecValOpt k f, cur with
    | none, none => none
    | some a, none => some a
    | none, some b => some b
    | some a, some b => some (min a b)

def vecVal (n : Nat) (f : Nat → DyRat) : Int := (vecValOpt n f).getD 0

theorem vecValOpt_scalePow2 (n : Nat) (a : Int) (f : Nat → DyRat) :
    vecValOpt n (fun i => DyRat.scalePow2 a (f i)) = (vecValOpt n f).map (· + a) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [vecValOpt]
    rw [ih]
    simp only [DyRat.scalePow2]
    by_cases hk : (f k).num = 0
    · have hb : ((f k).num == 0) = true := beq_iff_eq.mpr hk
      simp only [hb, ↓reduceIte]
      cases vecValOpt k f <;> rfl
    · have hb : ((f k).num == 0) = false := beq_false_of_ne hk
      simp only [hb, ↓reduceIte, Bool.false_eq_true]
      have hsc : v2DyRat ⟨(f k).num, (f k).exp + a⟩ = v2DyRat (f k) + a :=
        v2DyRat_scalePow2 a (f k)
      rw [hsc]
      cases vecValOpt k f with
      | none => rfl
      | some v =>
        simp only [Option.map_some]
        congr 1
        by_cases hle : v ≤ v2DyRat (f k)
        · have hle2 : v + a ≤ v2DyRat (f k) + a := by omega
          simp only [min, hle, hle2, ↓reduceIte]
        · have hle2 : ¬ (v + a ≤ v2DyRat (f k) + a) := by omega
          simp only [min, hle, hle2, ↓reduceIte]

theorem vecValOpt_isSome (n : Nat) (f : Nat → DyRat) (h : ∃ i, i < n ∧ (f i).num ≠ 0) :
    ∃ v, vecValOpt n f = some v := by
  induction n with
  | zero => obtain ⟨i, hi, _⟩ := h; omega
  | succ k ih =>
    obtain ⟨i, hi, hnz⟩ := h
    simp only [vecValOpt]
    by_cases hkn : (f k).num = 0
    · have hlt : i < k := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h1 | h2
        · exact h1
        · subst h2; exact absurd hkn hnz
      obtain ⟨v, hv⟩ := ih ⟨i, hlt, hnz⟩
      have hb : ((f k).num == 0) = true := beq_iff_eq.mpr hkn
      simp [hb, hv]
    · have hb : ((f k).num == 0) = false := beq_false_of_ne hkn
      simp only [hb, ↓reduceIte, Bool.false_eq_true]
      cases vecValOpt k f <;> exact ⟨_, rfl⟩

theorem vecVal_scalePow2 (n : Nat) (a : Int) (f : Nat → DyRat)
    (h : ∃ i, i < n ∧ (f i).num ≠ 0) :
    vecVal n (fun i => DyRat.scalePow2 a (f i)) = vecVal n f + a := by
  obtain ⟨v, hv⟩ := vecValOpt_isSome n f h
  unfold vecVal
  rw [vecValOpt_scalePow2, hv]
  rfl

/-- Per-product 2-adic deficit `k_r = -(v_2(U_r) + v_2(V_r) + v_2(W_r))`. -/
def termDeficit (nA nB nC : Nat) (U V W : Nat → DyRat) : Int :=
  -(vecVal nA U + vecVal nB V + vecVal nC W)

/-- General Dyadic Scalar Balancing Invariance (1): `k_r` is invariant under
    `(2^{a_r} * U_r, 2^{b_r} * V_r, 2^{c_r} * W_r)` whenever `a_r + b_r + c_r = 0`. -/
theorem dyadic_balancing_k_r_invariant (nA nB nC : Nat) (a b c : Int) (habc : a + b + c = 0)
    (U V W : Nat → DyRat)
    (hU : ∃ i, i < nA ∧ (U i).num ≠ 0)
    (hV : ∃ j, j < nB ∧ (V j).num ≠ 0)
    (hW : ∃ k, k < nC ∧ (W k).num ≠ 0) :
    termDeficit nA nB nC
      (fun i => DyRat.scalePow2 a (U i))
      (fun j => DyRat.scalePow2 b (V j))
      (fun k => DyRat.scalePow2 c (W k)) =
    termDeficit nA nB nC U V W := by
  unfold termDeficit
  rw [vecVal_scalePow2 nA a U hU, vecVal_scalePow2 nB b V hV, vecVal_scalePow2 nC c W hW]
  omega

/-- General Dyadic Scalar Balancing Invariance (2): trilinear product value is
    invariant under `(2^{a_r} * U_r, 2^{b_r} * V_r, 2^{c_r} * W_r)` whenever `a_r + b_r + c_r = 0`. -/
theorem dyadic_balancing_trilinear_invariant (a b c : Int) (habc : a + b + c = 0)
    (u v w : DyRat) :
    DyRat.mul (DyRat.mul (DyRat.scalePow2 a u) (DyRat.scalePow2 b v)) (DyRat.scalePow2 c w) =
    DyRat.mul (DyRat.mul u v) w := by
  simp only [DyRat.mul, DyRat.scalePow2]
  congr 1
  omega

theorem dyadic_balancing_sum_scaleToInt
    (R : Nat) (M : Int) (a b c : Nat → Int) (habc : ∀ r, r < R → a r + b r + c r = 0)
    (U V W : Nat → Nat → DyRat) (i j k : Nat) :
    sumRange R (fun r => DyRat.scaleToInt M
      (DyRat.mul (DyRat.mul (DyRat.scalePow2 (a r) (U r i)) (DyRat.scalePow2 (b r) (V r j)))
        (DyRat.scalePow2 (c r) (W r k)))) =
    sumRange R (fun r => DyRat.scaleToInt M (DyRat.mul (DyRat.mul (U r i) (V r j)) (W r k))) := by
  apply sumRange_congr
  intro r hr
  rw [dyadic_balancing_trilinear_invariant (a r) (b r) (c r) (habc r hr)]

/-- Evenness of `2^e` for `e >= 1`. -/
theorem pow2_even_of_pos (e : Nat) (he : 1 ≤ e) : (Int.ofNat (2 ^ e)) % 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [Nat.pow_succ, Nat.mul_comm]
  have : Int.ofNat (2 * 2 ^ k) = 2 * Int.ofNat (2 ^ k) := Int.natCast_mul 2 (2 ^ k)
  rw [this]; omega

/-- General 2-adic top-level vanishing theorem:
    If `2^K * sum_{r<R} P_r = 2^K * T` and `2^K * sum_{r in S} P_r = 2^K * T_S`
    with `K >= 1`, integer tensors `T, T_S`, and `k_r <= K` on `r ∉ S`,
    then the mod-2 sum of maximal-deficit terms `{r ∉ S | k_r = K}` vanishes everywhere. -/
theorem top_mod2_sum_zero_of_int_subsum
    (R : Nat) (K : Int) (hK : 1 ≤ K)
    (S : Nat → Bool) (k : Nat → Int) (u v w : Nat → Nat → Int)
    (T T_S : Nat → Nat → Nat → Int)
    (hkLe : ∀ r, r < R → S r = false → k r ≤ K)
    (hSub : ∀ a b c, sumRange R (fun r => if S r then Int.ofNat (2 ^ (K - k r).toNat) * u r a * v r b * w r c else 0) =
      Int.ofNat (2 ^ K.toNat) * T_S a b c)
    (hTotal : ∀ a b c, sumRange R (fun r => Int.ofNat (2 ^ (K - k r).toNat) * u r a * v r b * w r c) =
      Int.ofNat (2 ^ K.toNat) * T a b c) :
    ∀ a b c, sumRange R (fun r => if !(S r) && (k r == K) then u r a * v r b * w r c else 0) % 2 = 0 := by
  intro a b c
  have hDiff : sumRange R (fun r => if S r = false then Int.ofNat (2 ^ (K - k r).toNat) * u r a * v r b * w r c else 0) =
      Int.ofNat (2 ^ K.toNat) * (T a b c - T_S a b c) := by
    have h1 := hTotal a b c
    have h2 := hSub a b c
    have hSplit : sumRange R (fun r => Int.ofNat (2 ^ (K - k r).toNat) * u r a * v r b * w r c) -
        sumRange R (fun r => if S r then Int.ofNat (2 ^ (K - k r).toNat) * u r a * v r b * w r c else 0) =
        sumRange R (fun r => if S r = false then Int.ofNat (2 ^ (K - k r).toNat) * u r a * v r b * w r c else 0) := by
      rw [← sumRange_sub]
      apply sumRange_congr
      intro r _
      cases S r <;> simp
    rw [← hSplit, h1, h2, Int.mul_sub]
  have hRhsEven : (Int.ofNat (2 ^ K.toNat) * (T a b c - T_S a b c)) % 2 = 0 := by
    have hPow := pow2_even_of_pos K.toNat (by omega)
    have hMul : ∃ q, Int.ofNat (2 ^ K.toNat) = 2 * q := ⟨Int.ofNat (2 ^ K.toNat) / 2, by omega⟩
    rcases hMul with ⟨q, hq⟩
    rw [hq, Int.mul_assoc]; omega
  rw [← hDiff] at hRhsEven
  have hCong : sumRange R (fun r => if !(S r) && (k r == K) then u r a * v r b * w r c else 0) % 2 =
      sumRange R (fun r => if S r = false then Int.ofNat (2 ^ (K - k r).toNat) * u r a * v r b * w r c else 0) % 2 := by
    apply sumRange_mod2_congr
    intro r hr
    cases hSr : S r
    · simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
      by_cases hkr : k r = K
      · subst hkr
        have hsub0 : (k r - k r).toNat = 0 := by rw [Int.sub_self]; rfl
        have hb : (k r == k r) = true := beq_iff_eq.mpr rfl
        simp only [hb, hsub0, Nat.pow_zero, ↓reduceIte]
        have h1 : (Int.ofNat 1 : Int) = 1 := rfl
        rw [h1, Int.one_mul]
      · have hb : (k r == K) = false := beq_false_of_ne hkr
        have hkLt : k r ≤ K := hkLe r hr hSr
        have hDiffPos : 1 ≤ K - k r := by omega
        have hPos : 1 ≤ (K - k r).toNat := by omega
        have hEv := pow2_even_of_pos (K - k r).toNat hPos
        have hMul : ∃ q, Int.ofNat (2 ^ (K - k r).toNat) = 2 * q :=
          ⟨Int.ofNat (2 ^ (K - k r).toNat) / 2, by omega⟩
        rcases hMul with ⟨q, hq⟩
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [hq]
        simp only [Int.mul_assoc]
        omega
    · simp
  rw [hCong, hRhsEven]

/-- Any singleton active mod-2 product forces `= 1 (mod 2)` wherever all 3 factors are odd. -/
theorem singleton_active_product_mod2_one
    (R r0 : Nat) (hr0 : r0 < R) (active : Nat → Bool)
    (hAct : active r0 = true) (hUnique : ∀ r, r < R → r ≠ r0 → active r = false)
    (u v w : Nat → Nat → Int) (a b c : Nat)
    (hu : u r0 a % 2 ≠ 0) (hv : v r0 b % 2 ≠ 0) (hw : w r0 c % 2 ≠ 0) :
    sumRange R (fun r => if active r then u r a * v r b * w r c else 0) % 2 = 1 := by
  have hEq : sumRange R (fun r => if active r then u r a * v r b * w r c else 0) =
      sumRange R (fun r => if r == r0 then u r a * v r b * w r c else 0) := by
    apply sumRange_congr
    intro r hr
    by_cases hrr : r = r0
    · subst hrr; simp [hAct]
    · have hne : (r == r0) = false := beq_false_of_ne hrr
      simp [hUnique r hr hrr, hne]
  rw [hEq, sumRange_ite_single R r0 hr0]
  have hu1 : u r0 a % 2 = 1 % 2 := by omega
  have hv1 : v r0 b % 2 = 1 % 2 := by omega
  have hw1 : w r0 c % 2 = 1 % 2 := by omega
  rw [mul3_mod2_congr (u r0 a) 1 (v r0 b) 1 (w r0 c) 1 hu1 hv1 hw1]
  rfl

/-- General 2-Adic Deficit Lower Bound:
    Under the hypotheses of `top_mod2_sum_zero_of_int_subsum`, if `r0 < R` achieves
    maximal deficit `k r0 = K >= 1` outside `S` and is nonzero mod 2 at some `(a, b, c)`,
    there MUST exist a second distinct index `r1 < R` outside `S` also achieving `k r1 = K`
    (hence at least `2` maximal-deficit terms). -/
theorem deficit_ge_two_of_max
    (R : Nat) (K : Int) (hK : 1 ≤ K)
    (S : Nat → Bool) (k : Nat → Int) (u v w : Nat → Nat → Int)
    (T T_S : Nat → Nat → Nat → Int)
    (hkLe : ∀ r, r < R → S r = false → k r ≤ K)
    (hSub : ∀ a b c, sumRange R (fun r => if S r then Int.ofNat (2 ^ (K - k r).toNat) * u r a * v r b * w r c else 0) =
      Int.ofNat (2 ^ K.toNat) * T_S a b c)
    (hTotal : ∀ a b c, sumRange R (fun r => Int.ofNat (2 ^ (K - k r).toNat) * u r a * v r b * w r c) =
      Int.ofNat (2 ^ K.toNat) * T a b c)
    (r0 : Nat) (hr0 : r0 < R) (hS0 : S r0 = false) (hk0 : k r0 = K)
    (a b c : Nat) (hu : u r0 a % 2 ≠ 0) (hv : v r0 b % 2 ≠ 0) (hw : w r0 c % 2 ≠ 0) :
    ∃ r1, r1 < R ∧ r1 ≠ r0 ∧ S r1 = false ∧ k r1 = K := by
  apply Classical.byContradiction
  intro hNo
  have hUnique : ∀ r, r < R → r ≠ r0 → (!(S r) && (k r == K)) = false := by
    intro r hr hne
    by_cases hSr : S r = true
    · simp [hSr]
    · have hSrf : S r = false := Bool.eq_false_iff.mpr hSr
      by_cases hkr : k r = K
      · exact False.elim (hNo ⟨r, hr, hne, hSrf, hkr⟩)
      · have hb : (k r == K) = false := beq_false_of_ne hkr
        simp [hSrf, hb]
  have hZero := top_mod2_sum_zero_of_int_subsum R K hK S k u v w T T_S hkLe hSub hTotal a b c
  have hAct0 : (!(S r0) && (k r0 == K)) = true := by
    have hb : (k r0 == K) = true := beq_iff_eq.mpr hk0
    simp [hS0, hb]
  have hOne := singleton_active_product_mod2_one R r0 hr0 (fun r => !(S r) && (k r == K))
    hAct0 hUnique u v w a b c hu hv hw
  omega

-- ============================================================================
-- Section 3: General Theorems (2b): Multilinear Tucker Projection Rank Lemma
-- ============================================================================

/-- Bilinear rank-`R` tensor evaluation `T(U, V, W)[a, b, c] = ∑_{r < R} U r a * V r b * W r c`. -/
def evalRank1 (U V W : Nat → Nat → Int) (R a b c : Nat) : Int :=
  sumRange R (fun r => U r a * V r b * W r c)

/-- Padding a rank-`R` decomposition with zero terms yields a rank-`R'` decomposition (`R <= R'`). -/
theorem evalRank1_pad_zero (U V W : Nat → Nat → Int) (R R' : Nat) (hRR' : R ≤ R') :
    let U' := fun r a => if r < R then U r a else 0
    let V' := fun r b => if r < R then V r b else 0
    let W' := fun r c => if r < R then W r c else 0
    ∀ a b c, evalRank1 U' V' W' R' a b c = evalRank1 U V W R a b c := by
  intro U' V' W' a b c
  unfold evalRank1
  induction R' with
  | zero =>
    have : R = 0 := by omega
    subst this; rfl
  | succ k ih =>
    by_cases hRk : R = k + 1
    · subst hRk
      apply sumRange_congr
      intro r hr
      dsimp [U', V', W']
      simp [hr]
    · have hle : R ≤ k := by omega
      simp only [sumRange]
      have hnot : ¬ (k < R) := by omega
      have hz : U' k a * V' k b * W' k c = 0 := by simp [U', hnot]
      rw [hz, Int.add_zero]
      exact ih hle

/-- Projected factor matrix `(P * F)[r, i] = ∑_{a < D} P i a * F r a`. -/
def matMulRow (D : Nat) (P F : Nat → Nat → Int) (r i : Nat) : Int :=
  sumRange D (fun a => P i a * F r a)

/-- Mod-2 reduced projected factor matrix `(P * F)[r, i] mod 2`. -/
def matMulRowMod2 (D : Nat) (P F : Nat → Nat → Int) (r i : Nat) : Int :=
  (matMulRow D P F r i) % 2

/-- Multilinear Tucker projection `(P_A, P_B, P_C) · T`. -/
def tuckerProj (DA DB DC : Nat) (PA PB PC : Nat → Nat → Int)
    (T : Nat → Nat → Nat → Int) (i j k : Nat) : Int :=
  sumRange DA (fun a =>
    sumRange DB (fun b =>
      sumRange DC (fun c => PA i a * PB j b * PC k c * T a b c)))

theorem tuckerProj_congr (DA DB DC : Nat) (PA PB PC : Nat → Nat → Int)
    (T1 T2 : Nat → Nat → Nat → Int)
    (hT : ∀ a b c, a < DA → b < DB → c < DC → T1 a b c = T2 a b c) (i j k : Nat) :
    tuckerProj DA DB DC PA PB PC T1 i j k = tuckerProj DA DB DC PA PB PC T2 i j k := by
  unfold tuckerProj
  apply sumRange_congr; intro a ha
  apply sumRange_congr; intro b hb
  apply sumRange_congr; intro c hc
  rw [hT a b c ha hb hc]

theorem tuckerProj_mod2_congr (DA DB DC : Nat) (PA PB PC : Nat → Nat → Int)
    (T1 T2 : Nat → Nat → Nat → Int)
    (hT : ∀ a b c, a < DA → b < DB → c < DC → T1 a b c % 2 = T2 a b c % 2) (i j k : Nat) :
    tuckerProj DA DB DC PA PB PC T1 i j k % 2 = tuckerProj DA DB DC PA PB PC T2 i j k % 2 := by
  unfold tuckerProj
  apply sumRange_mod2_congr; intro a ha
  apply sumRange_mod2_congr; intro b hb
  apply sumRange_mod2_congr; intro c hc
  have hMod := hT a b c ha hb hc
  have h1 : T1 a b c = 2 * (T1 a b c / 2) + T1 a b c % 2 := by omega
  have h2 : T2 a b c = 2 * (T2 a b c / 2) + T2 a b c % 2 := by omega
  rw [h1, h2, hMod]
  simp only [Int.mul_add]
  have hA : PA i a * PB j b * PC k c * (2 * (T1 a b c / 2)) =
      2 * (PA i a * PB j b * PC k c * (T1 a b c / 2)) := by
    rw [Int.mul_left_comm _ 2]
  have hB : PA i a * PB j b * PC k c * (2 * (T2 a b c / 2)) =
      2 * (PA i a * PB j b * PC k c * (T2 a b c / 2)) := by
    rw [Int.mul_left_comm _ 2]
  rw [hA, hB]
  omega

theorem tuckerProj_scale_left (DA DB DC : Nat) (s : Int) (PA PB PC : Nat → Nat → Int)
    (T : Nat → Nat → Nat → Int) (i j k : Nat) :
    s * tuckerProj DA DB DC PA PB PC T i j k =
    tuckerProj DA DB DC PA PB PC (fun a b c => s * T a b c) i j k := by
  unfold tuckerProj
  rw [← sumRange_mul_left]
  apply sumRange_congr; intro a _
  rw [← sumRange_mul_left]
  apply sumRange_congr; intro b _
  rw [← sumRange_mul_left]
  apply sumRange_congr; intro c _
  rw [Int.mul_left_comm s]

theorem tuckerProj_eq_separable (DA DB DC : Nat) (PA PB PC : Nat → Nat → Int)
    (T : Nat → Nat → Nat → Int) (i j k : Nat) :
    tuckerProj DA DB DC PA PB PC T i j k =
    sumRange DA (fun a => PA i a *
      sumRange DB (fun b => PB j b *
        sumRange DC (fun c => PC k c * T a b c))) := by
  unfold tuckerProj
  apply sumRange_congr; intro a _
  rw [← sumRange_mul_left DB (PA i a)]
  apply sumRange_congr; intro b _
  rw [← Int.mul_assoc, ← sumRange_mul_left DC (PA i a * PB j b)]
  apply sumRange_congr; intro c _
  simp only [Int.mul_assoc]

/-- Fundamental Multilinear Tucker Identity:
    `(P_A, P_B, P_C) · T(U, V, W) = T(P_A U, P_B V, P_C W)`. -/
theorem tuckerProj_evalRank1 (DA DB DC R : Nat) (PA PB PC U V W : Nat → Nat → Int)
    (i j k : Nat) :
    tuckerProj DA DB DC PA PB PC (fun a b c => evalRank1 U V W R a b c) i j k =
    evalRank1 (matMulRow DA PA U) (matMulRow DB PB V) (matMulRow DC PC W) R i j k := by
  unfold tuckerProj evalRank1 matMulRow
  have hSwapA : sumRange DA (fun a => sumRange DB (fun b => sumRange DC (fun c =>
      PA i a * PB j b * PC k c * sumRange R (fun r => U r a * V r b * W r c)))) =
    sumRange DA (fun a => sumRange DB (fun b => sumRange R (fun r => sumRange DC (fun c =>
      (PA i a * U r a) * (PB j b * V r b) * (PC k c * W r c))))) := by
    apply sumRange_congr; intro a _
    apply sumRange_congr; intro b _
    rw [← sumRange_comm DC R]
    apply sumRange_congr; intro c _
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro r _
    simp only [Int.mul_assoc]
    rw [Int.mul_left_comm (PC k c) (U r a), Int.mul_left_comm (PB j b) (U r a),
        Int.mul_left_comm (PC k c) (V r b)]
  rw [hSwapA]
  have hSwapB : sumRange DA (fun a => sumRange DB (fun b => sumRange R (fun r =>
      sumRange DC (fun c => PA i a * U r a * (PB j b * V r b) * (PC k c * W r c))))) =
    sumRange R (fun r => sumRange DA (fun a => sumRange DB (fun b =>
      sumRange DC (fun c => PA i a * U r a * (PB j b * V r b) * (PC k c * W r c))))) := by
    have h1 : sumRange DA (fun a => sumRange DB (fun b => sumRange R (fun r =>
        sumRange DC (fun c => PA i a * U r a * (PB j b * V r b) * (PC k c * W r c))))) =
      sumRange DA (fun a => sumRange R (fun r => sumRange DB (fun b =>
        sumRange DC (fun c => PA i a * U r a * (PB j b * V r b) * (PC k c * W r c))))) := by
      apply sumRange_congr; intro a _
      exact sumRange_comm DB R _
    rw [h1]
    exact sumRange_comm DA R _
  rw [hSwapB]
  apply sumRange_congr; intro r _
  rw [sumRange_mul_sumRange DA DB]
  rw [← sumRange_mul_right DA _ (sumRange DC (fun c => PC k c * W r c))]
  apply sumRange_congr; intro a _
  rw [← sumRange_mul_right DB _ (sumRange DC (fun c => PC k c * W r c))]
  apply sumRange_congr; intro b _
  rw [← sumRange_mul_left DC]

/-- Multilinear Tucker Projection Rank Lemma over `Int`. -/
theorem tucker_projection_rank_int (DA DB DC R : Nat) (PA PB PC U V W : Nat → Nat → Int)
    (T : Nat → Nat → Nat → Int)
    (hDecomp : ∀ a b c, a < DA → b < DB → c < DC → evalRank1 U V W R a b c = T a b c) :
    ∀ i j k, evalRank1 (matMulRow DA PA U) (matMulRow DB PB V) (matMulRow DC PC W) R i j k =
      tuckerProj DA DB DC PA PB PC T i j k := by
  intro i j k
  rw [← tuckerProj_evalRank1]
  exact tuckerProj_congr DA DB DC PA PB PC _ T hDecomp i j k

theorem evalRank1_mod2_congr (R : Nat) (U1 V1 W1 U2 V2 W2 : Nat → Nat → Int)
    (a b c : Nat)
    (hU : ∀ r, r < R → U1 r a % 2 = U2 r a % 2)
    (hV : ∀ r, r < R → V1 r b % 2 = V2 r b % 2)
    (hW : ∀ r, r < R → W1 r c % 2 = W2 r c % 2) :
    evalRank1 U1 V1 W1 R a b c % 2 = evalRank1 U2 V2 W2 R a b c % 2 := by
  unfold evalRank1
  apply sumRange_mod2_congr
  intro r hr
  exact mul3_mod2_congr _ _ _ _ _ _ (hU r hr) (hV r hr) (hW r hr)

/-- Multilinear Tucker Projection Rank Lemma over `Zmod2`. -/
theorem tucker_projection_rank_mod2 (DA DB DC R : Nat) (PA PB PC U V W : Nat → Nat → Int)
    (T : Nat → Nat → Nat → Int)
    (hDecomp : ∀ a b c, a < DA → b < DB → c < DC → evalRank1 U V W R a b c % 2 = T a b c % 2) :
    ∀ i j k,
      evalRank1 (matMulRowMod2 DA PA U) (matMulRowMod2 DB PB V) (matMulRowMod2 DC PC W) R i j k % 2 =
      tuckerProj DA DB DC PA PB PC T i j k % 2 := by
  intro i j k
  have hMod : evalRank1 (matMulRowMod2 DA PA U) (matMulRowMod2 DB PB V) (matMulRowMod2 DC PC W) R i j k % 2 =
      evalRank1 (matMulRow DA PA U) (matMulRow DB PB V) (matMulRow DC PC W) R i j k % 2 := by
    apply evalRank1_mod2_congr
    · intro r _; unfold matMulRowMod2; omega
    · intro r _; unfold matMulRowMod2; omega
    · intro r _; unfold matMulRowMod2; omega
  rw [hMod, ← tuckerProj_evalRank1]
  exact tuckerProj_mod2_congr DA DB DC PA PB PC _ T hDecomp i j k

/-- Contrapositive Rank Lower-Bound Transfer under Tucker Projection. -/
theorem rank_lb_of_tucker_proj (DA DB DC dA dB dC R : Nat)
    (PA PB PC : Nat → Nat → Int)
    (T T_proj : Nat → Nat → Nat → Int)
    (hProj : ∀ i j k, i < dA → j < dB → k < dC → tuckerProj DA DB DC PA PB PC T i j k = T_proj i j k)
    (hNoF2 : ¬ ∃ U' V' W' : Nat → Nat → Int,
      ∀ i j k, i < dA → j < dB → k < dC → evalRank1 U' V' W' R i j k % 2 = T_proj i j k % 2) :
    (¬ ∃ U V W : Nat → Nat → Int,
      ∀ a b c, a < DA → b < DB → c < DC → evalRank1 U V W R a b c % 2 = T a b c % 2) ∧
    (¬ ∃ U V W : Nat → Nat → Int,
      ∀ a b c, a < DA → b < DB → c < DC → evalRank1 U V W R a b c = T a b c) := by
  have hNoOrigF2 : ¬ ∃ U V W : Nat → Nat → Int,
      ∀ a b c, a < DA → b < DB → c < DC → evalRank1 U V W R a b c % 2 = T a b c % 2 := by
    rintro ⟨U, V, W, hDecomp⟩
    apply hNoF2
    refine ⟨matMulRowMod2 DA PA U, matMulRowMod2 DB PB V, matMulRowMod2 DC PC W, ?_⟩
    intro i j k hi hj hk
    rw [tucker_projection_rank_mod2 DA DB DC R PA PB PC U V W T hDecomp i j k, hProj i j k hi hj hk]
  refine ⟨hNoOrigF2, ?_⟩
  rintro ⟨U, V, W, hExact⟩
  exact hNoOrigF2 ⟨U, V, W, fun a b c ha hb hc => by rw [hExact a b c ha hb hc]⟩

-- ============================================================================
-- Section 4: Concrete Witness & Subspace Data (Generated Deterministically)
-- ============================================================================

-- BEGIN GENERATED DATA
-- Auto-generated by gen_dyadic_lean.py from:
--   r01/manifest/witnesses/dumas_4x4x4_r48_Q.json
--   r01/track_b_lifting/dumas_4x4x4_r48_degroot_min_adds_Q.json
--   r03/track_d_int_res16_slp/res16_analysis.json

def dumasRows : List PackedRow := [
  ⟨1409373268, 22282497, 0, 16842752, 822752278852164963685721379138202472762083507518347185483677696, 3533694129556781213370065774891966193630875455367141557499398053666226176⟩,
  ⟨65792, 16777217, 68, 17408, 20769187434139384301098280155086848, 1125899906842628⟩,
  ⟨16, 269488128, 262148, 0, 107839786668602559178668060348078522694865490340219347274788616798208, 1645504557321206042154969182557350504987571568912038380047433728⟩,
  ⟨269484032, 1077956688, 18087936, 268435456, 53919893334301279592257033448701077568433831905197497300657375281152, 3533694129556768659358156944094073138949761172149862267474013309557276672⟩,
  ⟨1077941568, 353714197, 257, 20560, 3533694129556768659358156944094073138949761172145026564195554792858189824, 0⟩,
  ⟨1158680645, 272975120, 1140868096, 0, 822752278660603021077484591278675410947692998238953266181308416, 53919893346855483060107391701710840193689624095137495080393638936576⟩,
  ⟨64, 1077952512, 67108864, 1024, 383123885216472214589586756787577295904684780546162688, 89202980794122492566142873091719345930764288⟩,
  ⟨356521280, 1075134485, 65537, 4194368, 0, 3533694129556768659166595001485837031665352387468307571500273395243679744⟩,
  ⟨16842832, 67391488, 16844112, 1414811653, 1766874024725057757420609987244525096080262634736019544767563749469978625, 411376139330301510561043040843060546245754530756317901676937216⟩,
  ⟨65793, 16777216, 84, 5505024, 383123885216473575719054440541431149404240407525588996, 0⟩,
  ⟨1075123520, 356532245, 17408, 1140850688, 191561942608236107294793378393788647952342390272950272, 562949953421312⟩,
  ⟨272896068, 16777472, 18153792, 1413501973, 26959946667150735577099820843084745722451131239021845505891031318530, 1766847064778384329583297500787520006229737440017225222295433420633931776⟩,
  ⟨269484048, 4096, 5242881, 65616, 5846006549323611672814739330865132078640910041088, 89202980794122492566142873090593446024183808⟩,
  ⟨4112, 269484032, 268500992, 17825792, 4835703278458516699086848, 316912650057057350391355670528⟩,
  ⟨269553664, 16777489, 4, 65536, 53919893334301279589334074775529658408679028241546219497075863715842, 3533694130379533492222233661536360744188237682935306604828266226430115840⟩,
  ⟨1158694160, 272961605, 4194305, 65600, 44601490397061246283071436545296723012091904, 2923003275342370570249246592359315254183991443458⟩,
  ⟨67372293, 16842752, 256, 4116, 3533748049450128069044690747850578544314489961940124996084387837766533120, 158456325028528675195677835264⟩,
  ⟨16864340, 1414791425, 16777472, 268439552, 822752278660603021077484591289059846208437624967339071751847936, 3533694129556781213370065774847364703233814209086487972593330589003677696⟩,
  ⟨16781380, 272892160, 1163150593, 268505172, 1766874024725064034426564402621170537939922153040124271327506622230560768, 822752278756383992381602644931264317774959635579317368398020608⟩,
  ⟨1364263940, 67391825, 16781312, 268435712, 8589934592, 2923003274661805836407369665432566039311865085952⟩,
  ⟨268435472, 1052672, 1145307136, 0, 1645504557321211888161518506169023319722066730765658487078780928, 107839786668602559178668149551059316817041143833035380517860464918528⟩,
  ⟨1074872337, 67109888, 18174997, 1413480768, 1461501637330902918203684832716283019660227510272, 1766874024725051480318873139062123589110746599303633164563408064889225216⟩,
  ⟨16384, 1077936192, 16777472, 1342197760, 7067388259113537318333190002971674063309935587507311535764883321869303808, 1645504557321206042154969182578119692416875176147701848665489408⟩,
  ⟨1364264017, 67391748, 20481, 336, 158456325028528675187087900672, 8589934592⟩,
  ⟨269484037, 1077937408, 22283525, 1409372240, 1766847065189760469009379982608079610317941211546430327118432887355015168, 26959946673427741531515197488526605381969435343748405448763791900673⟩,
  ⟨72438097, 1359217668, 0, 1414791168, 53919893334301279589334030174039261347274288845081144962207220498432, 2923003274661805836407369665432566039311865085952⟩,
  ⟨67372036, 0, 0, 5140, 0, 107839786693710966126060789954106421527877736539290342210621382066176⟩,
  ⟨17039360, 67194960, 340, 1431655425, 26960358043290065877148857947709204967249612161654671548339206488065, 1766847064778390606685034348947620427718355931369612420852333311940427776⟩,
  ⟨1414812673, 16843092, 1024, 4, 2417851639792208302833666, 10384593717069692150549140077674496⟩,
  ⟨1077952576, 0, 335544320, 1310720, 4835703278458516699086848, 20769187434139310515247885223723008⟩,
  ⟨262148, 67109888, 16385, 320, 316912650130844326669014007808, 17179869188⟩,
  ⟨1074856960, 67125265, 1163137108, 268518657, 1766847064778384329679079933548673900377798868985508512645134645905588224, 26959946667150639794667015087019635865934002957368201293079211147264⟩,
  ⟨1162167568, 269488197, 0, 1028, 53919893346855483063030394977053210763938868269645171105310691033088, 822752278660603021122086081675736498774439369362086654686265344⟩,
  ⟨272629840, 1074810880, 65536, 1145044992, 1645504557512770907766479951668364884463259601409022566735020032, 3533748049450102960446184335605214051710437719062550899008006192870981632⟩,
  ⟨1074791685, 272629760, 5570817, 1426084948, 411376139426083943344498020472019519294037002753274920222851073, 1766874024725057757324827554461070116451303661687737072770606730924064768⟩,
  ⟨1364283729, 67372036, 0, 1310740, 0, 53919893334301279589334030174039261347432745170109673637394308399104⟩,
  ⟨67108864, 263172, 0, 1409307648, 316912650130844326669014007808, 107839786693710966120214783403421680387379243354571711702270579048448⟩,
  ⟨1078199364, 67125248, 256, 1409306624, 3533694129556768659166595001530438522052029198493052269849901718453747712, 53920716099134335227994080697751794617163470495881197861583840083970⟩,
  ⟨262144, 67109892, 256, 16777216, 5846006550684741140498493184718630508350803017728, 17179869188⟩,
  ⟨17039365, 67175680, 64, 17409, 3533694129556768659166597924489111693471188953294298106381964189034872832, 53919893334301471151276638410146556140652682633729097867556036804612⟩,
  ⟨16843009, 1414812756, 20, 1310720, 44601490397061246283071436545296723012091904, 191561942608236787859527220270715574702120203762794498⟩,
  ⟨4194368, 1073758208, 16842752, 1077936128, 7067388259113537318333190003060877044104058080068618705577018251194400768, 1645504557704329927371441397146937261770313161538264643894509568⟩,
  ⟨65536, 16777473, 65537, 0, 0, 7067388259113562426740131549694729406488397605602279626209300941463617536⟩,
  ⟨269549841, 16781312, 80, 5505025, 822752278660605944080759253094896412034428086062053579294769152, 3533748049450115514841217051530377020751749949929120064985709722999062530⟩,
  ⟨272961552, 1158694213, 16777216, 65536, 2417851639229258349543424, 158456325065422163343096938498⟩,
  ⟨1075123477, 356532288, 1409286144, 5505024, 0, 10384593717069655257623942611861504⟩,
  ⟨16842752, 257, 257, 4112, 7067388259113562427123255434911202982186682858709571391311317168927277056, 0⟩,
  ⟨67109956, 1078214656, 16778240, 0, 822752278852164963685720698573468630887574432408361588886732802, 3533748049450115514649658031925415575273177731075973718639401713407098880⟩
]

def dumasWShifts : List Nat := [2, 1, 1, 2, 2, 2, 1, 2, 3, 1, 2, 3, 1, 1, 2, 2, 2, 2, 3, 2, 1, 3, 1, 2, 3, 2, 1, 3, 2, 1, 1, 3, 2, 2, 3, 2, 1, 2, 1, 2, 2, 1, 1, 2, 2, 2, 1, 2]

def dumasTop8Indices : List Nat := [8, 11, 18, 21, 24, 27, 31, 34]

def dumasTop8Rows : List PackedRow := [
  ⟨16842832, 67391488, 16844112, 1414811653, 1766874024725057757420609987244525096080262634736019544767563749469978625, 411376139330301510561043040843060546245754530756317901676937216⟩,
  ⟨272896068, 16777472, 18153792, 1413501973, 26959946667150735577099820843084745722451131239021845505891031318530, 1766847064778384329583297500787520006229737440017225222295433420633931776⟩,
  ⟨16781380, 272892160, 1163150593, 268505172, 1766874024725064034426564402621170537939922153040124271327506622230560768, 822752278756383992381602644931264317774959635579317368398020608⟩,
  ⟨1074872337, 67109888, 18174997, 1413480768, 1461501637330902918203684832716283019660227510272, 1766874024725051480318873139062123589110746599303633164563408064889225216⟩,
  ⟨269484037, 1077937408, 22283525, 1409372240, 1766847065189760469009379982608079610317941211546430327118432887355015168, 26959946673427741531515197488526605381969435343748405448763791900673⟩,
  ⟨17039360, 67194960, 340, 1431655425, 26960358043290065877148857947709204967249612161654671548339206488065, 1766847064778390606685034348947620427718355931369612420852333311940427776⟩,
  ⟨1074856960, 67125265, 1163137108, 268518657, 1766847064778384329679079933548673900377798868985508512645134645905588224, 26959946667150639794667015087019635865934002957368201293079211147264⟩,
  ⟨1074791685, 272629760, 5570817, 1426084948, 411376139426083943344498020472019519294037002753274920222851073, 1766874024725057757324827554461070116451303661687737072770606730924064768⟩
]

def degrootInt32Indices : List Nat := [0, 1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 15, 17, 19, 20, 22, 23, 25, 26, 28, 29, 30, 32, 35, 36, 38, 40, 41, 42, 44, 45, 46]

def degrootRes16Indices : List Nat := [3, 8, 11, 14, 16, 18, 21, 24, 27, 31, 33, 34, 37, 39, 43, 47]

def degrootInt32Rows : List PackedRow := [
  ⟨1140850688, 268435456, 16842752, 256, 1766874024725051480223092167758005535458157534020041517140831378612420609, 6277101735386680763835794615583753113444248594033179361280⟩,
  ⟨1073758225, 285217088, 268435456, 1140850688, 0, 1208944266358702884257792⟩,
  ⟨1048576, 268439552, 16842756, 67371009, 1208925819614629174706176, 411376139330301510561043040837868249387219684681043327343132672⟩,
  ⟨1, 65792, 4, 65, 95780971304118053647396689196894323976171195136475136, 0⟩,
  ⟨352326912, 21, 17408, 4096, 1, 281474976710656⟩,
  ⟨67109888, 262144, 16778241, 67109124, 26960358043289970096177553829315270011263390106506980876069447401472, 0⟩,
  ⟨0, 256, 1077936144, 269484096, 5192296858534827628530496329220096, 1766847064778384329679078472047036569474880586072513282097777396429094912⟩,
  ⟨17, 64, 4259840, 0, 22301085480897544081208125913614496158515201, 0⟩,
  ⟨1, 16777472, 1140854852, 268452880, 0, 1766847064778384329583297500742918515827483896875618958121606201292619776⟩,
  ⟨16, 1052672, 262144, 4259840, 0, 22300745198530623142744644092262990680752128⟩,
  ⟨1048576, 268435472, 1052676, 263184, 411376139330301510561043040837868249387219684681043327343198208, 0⟩,
  ⟨0, 5376, 1048576, 4194304, 95780971304118053652588986055429151604983166442405888, 340282366920938463481821351505477763073⟩,
  ⟨1141899332, 272891920, 1024, 4096, 1, 281479271677952⟩,
  ⟨1073741888, 4194304, 268436496, 67112964, 1766874024725051480223092167758005535458157534020041498694087304902868992, 0⟩,
  ⟨16, 268439552, 269501440, 1145311232, 411376139330301510538742295639337626245683966408394965837152256, 1208925819614629174771712⟩,
  ⟨4, 263168, 1024, 16640, 4295032832, 0⟩,
  ⟨64, 4210688, 1090519040, 67108864, 0, 5192376086697341892868089873170432⟩,
  ⟨0, 64, 1094778880, 16640, 1766874024725051480223092167758005535458157534020041498694087304902868992, 5192376086697341893149569144848384⟩,
  ⟨4521984, 0, 0, 16, 0, 1461523938416383815747764831897930275449206734848⟩,
  ⟨272896000, 1141916672, 67108864, 16777216, 18446744073709551616, 5192376086697341892868089873170432⟩,
  ⟨262144, 0, 1052672, 16, 26960358043289970097639077767391371460090216474941536544091180957696, 0⟩,
  ⟨17664, 0, 1073741824, 268435456, 0, 79229371458530696296428208128⟩,
  ⟨1376256, 352326912, 1, 4, 340282366920938463463374607431768211456, 95780971304118053647396689196894323976171195136475136⟩,
  ⟨0, 4194304, 269484032, 16, 5192376086697341892868089873170432, 1766874024725051480318874600563760920008472426901768538953278155971887104⟩,
  ⟨0, 69, 0, 16640, 4295032833, 0⟩,
  ⟨0, 1157627904, 16777217, 256, 0, 26960358049567071831564234593151059434471056522609336320533481914368⟩,
  ⟨1048576, 4456448, 1048576, 0, 95782432805755384555507268968424382152340420213866496, 340282366920938463481821351505477763073⟩,
  ⟨1024, 0, 1077940224, 269500416, 79229371440083952227013689344, 26960358043289970096177553829315270011263390106506980876069447401472⟩,
  ⟨1073741824, 285212672, 1, 16842752, 1208944266358702884257792, 411382416432036897241807216909658377992099250411095223145857024⟩,
  ⟨0, 352321536, 65792, 1, 1766847064778384329679078472047036569474880586072513282098058871405805568, 6277101735386680764176071790128604879565730051895802724353⟩,
  ⟨1, 0, 4276480, 65, 0, 1766847064778384329679078472047036569474880586072513282098058871405805568⟩,
  ⟨1074856000, 289406993, 4, 16, 22301085480897544079999181647255793274191872, 0⟩
]

def degrootRes16Rows : List PackedRow := [
  ⟨268435472, 1310720, 2080, 69214212, 0, 26960769419429300397688137173101306410135918861909934567762591612928⟩,
  ⟨1141900352, 277090304, 138412032, 33570816, 340282366920938463481821351505477763072, 10384752173394683785736179746340864⟩,
  ⟨4461824, 1048576, 4194304, 2113536, 26959946667150639794667015087700195407479021349504215184114565775362, 191561942608236107305178130567183331738641524267679744⟩,
  ⟨1073745920, 17825792, 33685508, 67108866, 2417870085973332058963968, 822752278660603021122086421958103419712902832736694086454476800⟩,
  ⟨293863441, 1074790464, 67108868, 32, 44602170961795088159998363294511586548383744, 26959946667150639794667015087019630673637144422540572481107905216512⟩,
  ⟨1225790784, 4456481, 18432, 4202496, 562954248388608, 26959946667150639794667015087019630673637144422540572481103610249218⟩,
  ⟨256, 4194304, 2151677984, 538984448, 10384752173394683785736184041308160, 3533721089503435809997951611109160158580434809289449104768035896468439040⟩,
  ⟨352327168, 1310721, 8, 4210690, 191561942608236107294793378393788647952342390272950272, 340282366920938463481821351505477763072⟩,
  ⟨268435520, 1140850688, 37879808, 16896, 3533748049450102960446184335516011411198681988978546479209526115283501058, 10384752173394683786299138289696768⟩,
  ⟨1073741889, 20971776, 536889376, 2285903880, 4294967296, 3533721089503435809806389668500924051285641430895660456815693506195488768⟩,
  ⟨1040, 268439552, 2222989316, 539002880, 26960769419429300397688092571610909348889635790473389271035284553728, 2417851639229262644510720⟩,
  ⟨352321537, 0, 2, 4342272, 340282366920938463481821351505477763074, 3533694129556768659358156944094073138949761172145026564196117742811611136⟩,
  ⟨263233, 0, 67108868, 33280, 8590065664, 340282366920938463481821351505477763072⟩,
  ⟨285218368, 1073741841, 536870912, 2214592516, 4294967296, 26959946667150639794667015087019630673637146840429105198509378764800⟩,
  ⟨33, 1052736, 75628544, 4, 0, 44601830679428167223952770005877486839267328⟩,
  ⟨1224737792, 262144, 67109380, 33554434, 53920716086579940192355107658630540022526780213032408496212604354560, 340282366920938463463374607431768211456⟩
]

def tRes16Packed : List (List (Nat × Nat)) := [
  [
    (1, 1766847064778384329583297500742918515827483896875618958121887676269330432), (1766847064778384329583297500765219601308381440955618139768861994566877184, 95780971304118053647396689196894323976171195136475136), (4294967296, 1766847064778384329583297500765219601308381440955618139768861994566811648), (0, 0),
    (1766847064778384329679078472047036569474880586072513282098058871405805568, 4295032833), (1, 1766847064778384329583297500742918515827483896875618958121887676269330432), (1766847064778384329583297500742918515827483896875618958121887676269330432, 1), (95780971304118053647396689196894323976171195136475136, 4295032832),
    (1766847064778384329679078472047036569474880586072513282098058871405805568, 22301085480897544081208125913614496158515201), (0, 0), (0, 0), (1766847064778384329679078472047036569474880586072513282098058871405805568, 22301085480897544081208125913614496158515201),
    (0, 0), (1766847064778384329583297500742918515827483896875618958121606201292619776, 1208944266358702884257792), (1208944266358702884257792, 1766847064778384329583297500742918515827483896875618958121606201292619776), (1766847064778384329583297500742918515827483896875618958121606201292619776, 1208944266358702884257792)
  ],
  [
    (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)
  ],
  [
    (0, 0), (411376139330301510583344126318765793467218866328299120617390080, 0), (0, 411376139330301510583344126318765793467218866328299120617390080), (0, 0),
    (0, 0), (1208925819614629174706178, 822752278660603021099785336477205875632903651090001247428673536), (822752278660603021099785336477205875632903651090001247428673536, 1208925819614629174706178), (1208925819614629174771713, 411376139330301510538742295639337626245683966408676440813862912),
    (0, 44601830679428167223952770005877486839267328), (0, 0), (22300745198530623142744644092262994975784960, 0), (411376139330301510538742295639337626245683966408676440813862912, 44601830679428167225161695825492116014039041),
    (0, 0), (411376139330301510538742295639337626245683966408394965837152256, 2417870085973332059029504), (2417870085973332059029504, 411376139330301510538742295639337626245683966408394965837152256), (411376139330301510538742295639337626245683966408394965837152256, 2417870085973332059029504)
  ],
  [
    (0, 0), (1766874024725051480223092167758005535458157534020041498694087304902868992, 22301085480897544079999181647255793274191872), (22301085480897544079999181647255793274191872, 1766874024725051480223092167758005535458157534020041498694087304902868992), (0, 0),
    (5192376086697341893149564849881088, 1766874024725051480223092167758005535458157534020041498694087304902934529), (281479271677952, 1766874024725051480223092167758005535458157534020041498694087304902868993), (1766874024725051480223092167758005535458157534020041498694087304902868993, 281479271677952), (5192376086697341893149564849881088, 1766874024725051480223092167758005535458157534020041498694087304902934529),
    (1766874024725051480223092167780306620939055078101249624607701801061384193, 5192376086697341893149569144848384), (0, 0), (0, 0), (1766874024725051480223092167780306620939055078101249624607701801061384193, 5192376086697341893149569144848384),
    (1766874024725051480223092167758005535458157534020041498694087304902868993, 281479271677952), (1766874024725051480223092167758005535458157534021250442960446007787192320, 5192376086697341892868089873170432), (4294967296, 1766874024725051480223092167758005535458157534021250442960446007787126784), (1766874024725051480223092167758005535458157534021250442960446007787126784, 4294967296)
  ],
  [
    (340282366920938463481821351505477763072, 191561942608236107294793378393788647952342390272950272), (191561942608236107294793378394997573771957019447656448, 1766847064778384329583297500742918856109850817814082421496213633060831232), (5192376086697341892868089873170432, 95780971304118053647396689196894323976171195136475136), (0, 0),
    (0, 0), (1766847064778384329583297500742918515827483896875618958121887676269330432, 1), (1, 1766847064778384329583297500742918515827483896875618958121887676269330432), (1766847064778384329583297500742918515827483896875618958121887676269330432, 1),
    (0, 0), (0, 0), (1766847064778384329774859443351154623122277275269407606074230066542280704, 340282366920938463481821351505477763073), (340282366920938463481821351505477763073, 1766847064778384329774859443351154623122277275269407606074230066542280704),
    (0, 0), (1208944266358702884257792, 1766847064778384329583297500742918515827483896875618958121606201292619776), (3533694129556768659262375972789955085302364482948132240219383597721714688, 5192376089115230425585495641686016), (5192376089115230425585495641686016, 3533694129556768659262375972789955085302364482948132240219383597721714688)
  ],
  [
    (340282366920938463463374607431768211456, 26960358043290065877148857947368917407952587000830957047264583876608), (26960358043290065877148857947368917407952587000830957047264583876608, 340282366920938463463374607431768211456), (0, 0), (0, 0),
    (26960358043289970096177553829315270011263390106525427620143156953088, 4295032832), (1208925819896108446449664, 26960358043289970096177553829315270011263390106506980876069447401473), (26960358043289970096177553829315270011263390106506980876069447401473, 1208925819896108446449664), (5192376087906267712764194024587264, 26960358043289970096177553829315270011263390106506980876069447401473),
    (0, 0), (0, 0), (95780971304118053652589065284800591688935393456095232, 26960358043289970096177553829655552378184328569988802227574925164545), (26960358043289970096177553829655552378184328569988802227574925164545, 95780971304118053652589065284800591688935393456095232),
    (5192376086697341892868089873170432, 26960358043289970096177553829315270011263390106525427620143156953088), (26960358043289970096177553829315270011263390106525427620143156953088, 5192376086697341892868089873170432), (4295032832, 26960358043289970096177553829315270011263390106525427620143156953088), (26960358043289970096177553829315270011263390106525427620143156953088, 4295032832)
  ],
  [
    (411376139330301510561043381120235170325683148055650759111344128, 95780971304118053647396689198103249795785824311181312), (95780971304118053647396689198103249795785824311181312, 411376139330301510561043381120235170325683148055650759111344128), (0, 0), (0, 0),
    (0, 0), (411376139330301510538742295639337626245683966408676440813862912, 1208925819614629174771713), (1208925819614629174771713, 411376139330301510538742295639337626245683966408676440813862912), (411376139330301510538742295639337626245683966408676440813862912, 1208925819614629174771713),
    (2417870085973332059029504, 411376139330301510538742295639337626245683966408394965837152256), (0, 0), (411376139426082481842860349291926691529275632277715725823508480, 340282366920939672407640966134652534785), (22301085480897544082417051733229125333286913, 411376139426082481842860349286734315442578290384847635950338048),
    (1208944266358702884257792, 411376139330301510561043040843060625473917026573911417216303104), (22300745203722999229441985985131080553922560, 0), (411376139330301510538742295639337626245683966408394965837152256, 2417870085973332059029504), (2417870085973332059029504, 411376139330301510538742295639337626245683966408394965837152256)
  ],
  [
    (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)
  ],
  [
    (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)
  ],
  [
    (26960358043290065877148857947368917407952587000830957047264583876608, 340282366920938463463374607431768211456), (340282366920938463463374607431768211456, 26960358043290065877148857947368917407952587000830957047264583876608), (26960358043289970096177553829315270011263390106506980876073742434304, 340282366920938463463374607431768211456), (0, 0),
    (340282366920938463463374607431768211456, 26960358043289970096177553829315270011263390106506980876073742434304), (26960358043289970096177576130060468541886531642225253524430953447425, 281474976710656), (281474976710656, 26960358043289970096177576130060468541886531642225253524430953447425), (95780971304118053647396689196894323976171195136475136, 4295032832),
    (0, 0), (0, 0), (95780971304118053652589065283591665869320759986356224, 26960358043289970096177576130400750908807470105707074875936431210497), (0, 0),
    (26960358043289970096177553829315270011263390106525427620143156953088, 5192376086697341892868089873170432), (5192376086697341892868089873170432, 26960358043289970096177553829315270011263390106525427620143156953088), (0, 0), (0, 0)
  ],
  [
    (95780971304118053647396689198103249795785824311181312, 411376139330301510561043381120235170325683148055650759111344128), (0, 95780971326418798845927312339638968068434185817227264), (411376139330301510583344126318765793467218866328299120617390080, 0), (0, 0),
    (0, 0), (411376139330301510561043040837868249387219684681324806614876160, 1), (1, 411376139330301510561043040837868249387219684681324806614876160), (0, 0),
    (411376139330301510583344126318765793467218866328299120617390080, 0), (0, 0), (340282366920938463481821351505477763073, 411376139426082481865161094490457314670811350550364091624521728), (95780971326418798845927312339638968068434185817227264, 0),
    (411376139330301510561043040843060625473917026573911417216303104, 1208944266358702884257792), (1208944266358702884257792, 411376139330301510561043040843060625473917026573911417216303104), (0, 0), (0, 0)
  ],
  [
    (0, 0), (22301085480897544079999181647255793274191872, 1766874024725051480223092167758005535458157534020041498694087304902868992), (3533748049450102960541965306820129124563711757236977321364345804942213120, 44602170966987464246695705187379676421554176), (0, 0),
    (0, 0), (1766874024725051480223092167758005535458157534020041498694087304902868993, 281479271677952), (281479271677952, 1766874024725051480223092167758005535458157534020041498694087304902868993), (0, 0),
    (0, 0), (0, 0), (10384752173394683786017659018018816, 1766874024725051480223092167758005875740524454958504980515438810380632065), (0, 0),
    (340282366920938463481821351505477763072, 10384752173394683785736179746340864), (22300745208915375314930402058384541252321280, 1766874024725051480223092167758005535458157534020041517140831378612420608), (5192376086697341892868089873170432, 95780971304118053647396689196894323976171195136475136), (95780971304118053647396689196894323976171195136475136, 5192376086697341892868089873170432)
  ],
  [
    (340282366920939672407640966134652469249, 1766874025547803759075257131466026979230156788046733797736149463332814848), (411376139426082481865161094485264938584114008657214522479607808, 1766847064778384329583297500742918515827483896875618958121606201292619776), (1766874024725051480223092167758005535458157534020041498694087304902868992, 22301085480897544079999181647255793274191872), (0, 0),
    (1766874025136427619649174649600865884744891849462619789078934940853207040, 340282366920938463463374607431768211457), (1766847064778384329583297500742918515827483896875618958121887676269330432, 1), (1, 1766847064778384329583297500742918515827483896875618958121887676269330432), (1766847064778384329583297500742918515827483896875618958121887676269330432, 1),
    (1766847065189760469009379982608079610312748835459732966779102198748938240, 1208944266358702884257793), (0, 0), (0, 0), (0, 0),
    (22301085480897544079999181647255793274191872, 26959946667150639794667015087019630673637145631484838839806494507008), (1208944266358702884257792, 1766847064778384329583297500742918515827483896875618958121606201292619776), (1766847064778384329583297500742918515827483896875618958121606201292619776, 1208944266358702884257792), (1208944266358702884257792, 1766847064778384329583297500742918515827483896875618958121606201292619776)
  ],
  [
    (680564733841876926926749214863536422913, 1766900985494470909715051798458813253662299802049620620035982205437083648), (26960358043290065877148857947368917407952587000830957047264583876608, 340282366920938463463374607431768211456), (0, 0), (0, 0),
    (3533775010219522389842362994912700735473060646872767813200360913936318464, 340287559297025160805267475525936349184), (562954248388608, 26959946667150639794667015087019630673637144422540572481103610249218), (26959946667150639794667015087019630673637144422540572481103610249218, 562954248388608), (1766847064778384329583297500742918515827483896875618958121887676269330432, 1),
    (95780971304118053652589065283591665869602239258034176, 26959946667150639794667015087359913040558082886022393832609088012290), (0, 0), (0, 0), (0, 0),
    (10384752173394683786017659018018816, 1766927945441138060163284522865664165998180060800254549549327591216775169), (26960358043289970096177553829315270011263390106525427620143156953088, 5192376086697341892868089873170432), (0, 0), (0, 0)
  ],
  [
    (340282366920938463481821351505477763073, 1766847064778384329774859443351154623122277275269407606074230066542280704), (95780971326418798845927312339638968068434185817227264, 0), (0, 411376139330301510583344126318765793467218866328299120617390080), (0, 0),
    (95780971304118053652589065283591665869602239258034176, 26959946667150639794667015087359913040558082886022393832609088012290), (0, 22300745198530623142744644092262994975784960), (22300745198530623142744644092262994975784960, 0), (411376139330301510538742295639337626245683966408676440813862912, 1208925819614629174771713),
    (3533721089503435809902170639805042104933038120092554780791864701331963904, 5192376086697341892868094168137728), (0, 0), (26960769419429300397688114872356107879512777326191661919396790534144, 1208925819614629174706176), (1766847064778384329583297500742918515827483896876827883941220830467391488, 411376139330301510538742295639337626245683966408394965837152256),
    (1766874024725051480223092167758005875740524454958504980515438810380632065, 10384752173394683786017659018018816), (22300745203722999229441985985131080553922560, 0), (411376139330301510538742295639337626245683966408394965837152256, 2417870085973332059029504), (2417870085973332059029504, 411376139330301510538742295639337626245683966408394965837152256)
  ],
  [
    (22301085480897544079999181647255793274191872, 26959946667150639794667015087019630673637145631484838839806494507008), (1766874024725051480223092167758005535458157534020041498694087304902868992, 22301085480897544079999181647255793274191872), (22301085480897544079999181647255793274191872, 1766874024725051480223092167758005535458157534020041498694087304902868992), (0, 0),
    (1766900985083094770193188345311834850728168797410148024121707448059822081, 5192376086697341893149569144848384), (281479271677952, 1766874024725051480223092167758005535458157534020041498694087304902868993), (1766874024725051480223092167758005535458157534020041498694087304902868993, 281479271677952), (0, 0),
    (5192376087906267712764198319554560, 1766874025136427619553393678319048916578392704345724646749738064014213121), (0, 0), (0, 0), (0, 0),
    (10384752174603609605632288192724992, 1766900985494470909523489855872878231848403967735831172177358207171166209), (1766874025136427619553393678296747831097495160265725465102482270740021248, 5192376087906267712482719047876608), (1208944266358702884257792, 1766847064778384329583297500742918515827483896875618958121606201292619776), (1766847064778384329583297500742918515827483896875618958121606201292619776, 1208944266358702884257792)
  ]
]

def g0Indices : List Nat := [3, 16, 33, 39]

def g0Rows : List PackedRow := [
  ⟨268435472, 1310720, 2080, 69214212, 0, 26960769419429300397688137173101306410135918861909934567762591612928⟩,
  ⟨293863441, 1074790464, 67108868, 32, 44602170961795088159998363294511586548383744, 26959946667150639794667015087019630673637144422540572481107905216512⟩,
  ⟨1040, 268439552, 2222989316, 539002880, 26960769419429300397688092571610909348889635790473389271035284553728, 2417851639229262644510720⟩,
  ⟨285218368, 1073741841, 536870912, 2214592516, 4294967296, 26959946667150639794667015087019630673637146840429105198509378764800⟩
]

def PA0Mat : List (List Int) := [
  [0, 0, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def PB0Mat : List (List Int) := [
  [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
]

def PC0Mat : List (List Int) := [
  [0, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def T4_2G0Data : List (List (List Int)) := [
  [
    [-1, 0, 1, 1],
    [-2, 0, 1, 1],
    [1, 0, -1, -1],
    [0, 0, 0, 0]
  ],
  [
    [0, -1, -1, 1],
    [0, 0, 0, 0],
    [0, -1, -1, 1],
    [0, 2, 1, -1]
  ],
  [
    [0, 0, 1, 0],
    [0, 0, 0, 0],
    [0, 0, 0, -1],
    [0, 0, 0, 0]
  ],
  [
    [0, 0, 0, 1],
    [0, 0, 0, 0],
    [0, 0, -1, 0],
    [0, 0, 0, 0]
  ]
]

def PA8Mat : List (List Int) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 1, 1, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def PB8Mat : List (List Int) := [
  [1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
]

def PC8Mat : List (List Int) := [
  [1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
]

def T8Data : List (List (List Int)) := [
  [
    [1, -1, -1, -1, 0, 0, 0, -1],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 0, 1, 0, 0, 0, 1],
    [1, 0, 0, 0, 0, 0, 1, 0],
    [1, -1, 0, -1, 0, 0, 0, -1],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 1, 1, 0, 0, 1, 1],
    [0, 1, 0, 1, 1, -1, 1, 1]
  ],
  [
    [2, -1, -1, -1, 0, 0, -1, -2],
    [0, -1, -1, -1, 1, 0, 0, 0],
    [-1, 0, -1, 0, 1, 0, 1, 2],
    [0, 1, 1, 1, -1, 0, 0, 0],
    [1, 0, 1, 1, -1, 0, 0, -1],
    [0, -1, -1, -1, 1, 0, 0, 0],
    [-2, 2, 2, 2, -1, 0, 1, 2],
    [-1, 2, 1, 1, -1, 0, 0, 1]
  ],
  [
    [0, 0, 0, 1, 1, -1, 1, 1],
    [-1, 1, 1, 0, -2, 1, -1, 0],
    [-1, 1, 1, 0, -2, 1, -1, -1],
    [1, -1, -1, 0, 2, -1, 0, 0],
    [1, -1, -1, -1, 1, 0, 0, 0],
    [-1, 1, 1, 1, -1, 0, 0, 0],
    [1, -1, -1, -2, 0, 1, -1, -1],
    [1, -1, -1, 0, 2, -1, 1, 0]
  ],
  [
    [-1, 0, 1, 0, -1, 1, 0, 0],
    [1, -1, -1, 0, 2, -1, 1, 0],
    [1, -1, -1, 0, 2, -1, 0, 0],
    [-1, 1, 1, 0, -2, 1, 0, 0],
    [-1, 1, 1, 0, -1, 0, 0, 0],
    [1, 0, -1, 0, 1, -1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 1, 0, -2, 1, -1, 0]
  ],
  [
    [0, 0, 0, 0, 0, 0, -1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, -1, 0],
    [0, 1, 0, 1, 0, 0, 0, 1],
    [0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, -1, 0, -1, -1, 1, -1, -1]
  ],
  [
    [0, 0, 0, 0, 0, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 1, -2, 1, 0]
  ],
  [
    [0, 0, 0, 1, 1, -1, 0, 0],
    [0, 0, 1, -1, -1, 1, -1, -1],
    [0, 0, 1, -1, -1, 1, 0, 0],
    [0, 0, 0, 1, 1, -1, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, -1, -1, 1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0]
  ],
  [
    [-1, 0, 1, 0, 0, 0, 0, 0],
    [0, 1, 0, 1, 0, 0, 1, 1],
    [0, 1, 1, 1, -1, 0, 0, 0],
    [0, -1, -1, -1, 1, 0, 0, 0],
    [0, -1, -1, -1, 1, 0, 0, 0],
    [0, 1, 1, 1, -1, 0, 0, 0],
    [1, -1, -2, -1, 1, 0, 0, 0],
    [0, -1, -1, -1, 0, 1, -1, 0]
  ]
]

def T8Mod2Slices : List (List Nat) := [
  [143, 0, 139, 65, 139, 0, 206, 250],
  [78, 30, 85, 30, 157, 30, 80, 157],
  [248, 103, 231, 39, 31, 31, 231, 103],
  [53, 103, 39, 39, 23, 53, 0, 103],
  [64, 0, 64, 64, 138, 2, 0, 250],
  [224, 0, 192, 0, 8, 0, 0, 88],
  [56, 252, 60, 56, 8, 0, 252, 0],
  [5, 202, 30, 30, 30, 30, 27, 110]
]

def T8Minors : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [
    (0, 2, 3, 7, 0, 1, 2, 4),
    (0, 1, 2, 4, 0, 1, 3, 4),
    (0, 1, 2, 3, 0, 1, 6, 7),
    (0, 1, 2, 3, 0, 3, 6, 7),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 6),
    (0, 1, 3, 4, 0, 3, 4, 6),
    (0, 1, 2, 4, 0, 1, 4, 6),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 4, 6),
    (0, 1, 2, 3, 0, 2, 3, 7),
    (0, 2, 4, 5, 0, 1, 3, 6),
    (0, 2, 3, 4, 0, 1, 3, 7),
    (0, 1, 2, 5, 0, 1, 2, 3),
    (0, 1, 3, 5, 0, 1, 2, 3),
    (0, 4, 5, 7, 1, 3, 4, 6)
  ],
  [
    (0, 2, 3, 5, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 1, 4, 6),
    (0, 1, 2, 4, 0, 1, 2, 7),
    (0, 1, 2, 4, 0, 1, 3, 6),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 4, 0, 1, 2, 3),
    (0, 3, 4, 5, 0, 1, 3, 7),
    (0, 1, 4, 5, 0, 1, 3, 4),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 5, 0, 1, 4, 5),
    (0, 1, 2, 3, 0, 2, 3, 6),
    (0, 2, 3, 4, 0, 1, 6, 7),
    (0, 2, 3, 5, 0, 1, 3, 5),
    (0, 1, 2, 3, 0, 1, 3, 6),
    (0, 1, 2, 3, 0, 1, 2, 6),
    (0, 2, 4, 7, 3, 4, 5, 6)
  ],
  [
    (0, 2, 3, 4, 0, 1, 2, 3),
    (0, 1, 2, 6, 0, 1, 4, 5),
    (0, 1, 3, 6, 0, 1, 5, 7),
    (0, 1, 2, 4, 0, 3, 4, 6),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 6),
    (0, 1, 2, 3, 0, 3, 5, 7),
    (0, 1, 2, 3, 0, 1, 6, 7),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 4, 6),
    (0, 1, 2, 3, 0, 2, 3, 6),
    (0, 5, 6, 7, 0, 1, 3, 5),
    (0, 2, 3, 5, 0, 1, 3, 5),
    (0, 1, 2, 4, 0, 1, 3, 5),
    (0, 1, 2, 3, 0, 1, 2, 6),
    (0, 2, 3, 4, 1, 5, 6, 7)
  ],
  [
    (0, 2, 3, 4, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 1, 4, 6),
    (0, 1, 2, 3, 0, 1, 5, 6),
    (0, 1, 4, 5, 0, 1, 3, 7),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 5, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 3, 5, 6),
    (0, 1, 2, 5, 0, 1, 4, 6),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 4, 0, 1, 3, 4),
    (0, 1, 3, 4, 0, 1, 2, 3),
    (0, 2, 4, 5, 0, 1, 3, 6),
    (0, 2, 3, 7, 0, 1, 3, 4),
    (0, 1, 2, 3, 0, 1, 3, 6),
    (0, 1, 2, 3, 0, 1, 2, 7),
    (0, 1, 2, 4, 2, 3, 4, 6)
  ],
  [
    (0, 1, 3, 4, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 3, 4, 0, 1, 2, 7),
    (0, 1, 2, 3, 0, 2, 6, 7),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 3, 4, 0, 1, 2, 7),
    (0, 1, 2, 3, 0, 2, 6, 7),
    (0, 1, 2, 3, 0, 1, 2, 7),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 5, 0, 1, 2, 6),
    (0, 1, 3, 5, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 6),
    (0, 1, 2, 4, 1, 2, 3, 7)
  ],
  [
    (0, 1, 3, 4, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 6),
    (0, 1, 3, 4, 0, 1, 2, 7),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 3, 5, 0, 1, 2, 3),
    (0, 1, 2, 4, 0, 1, 2, 6),
    (0, 1, 2, 3, 0, 1, 2, 6),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 4, 5, 0, 1, 2, 5),
    (0, 1, 2, 3, 0, 2, 3, 6),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 7),
    (0, 1, 3, 7, 2, 3, 5, 7)
  ],
  [
    (0, 1, 2, 3, 0, 1, 2, 5),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 6),
    (0, 1, 2, 3, 0, 2, 5, 7),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 5),
    (0, 1, 2, 4, 0, 2, 3, 6),
    (0, 1, 2, 3, 0, 1, 2, 6),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 2, 6, 7),
    (0, 1, 2, 3, 0, 2, 3, 6),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 3, 4, 0, 1, 2, 3),
    (0, 1, 2, 3, 2, 3, 5, 6)
  ],
  [
    (0, 1, 2, 3, 0, 1, 2, 5),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 7),
    (0, 1, 2, 3, 0, 2, 5, 6),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 5),
    (0, 1, 4, 5, 0, 1, 2, 7),
    (0, 1, 3, 4, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 4, 0, 1, 2, 6),
    (0, 1, 2, 3, 0, 2, 3, 7),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 6),
    (0, 1, 2, 7, 0, 1, 2, 4)
  ],
  [
    (0, 1, 2, 5, 0, 1, 2, 6),
    (0, 1, 4, 7, 0, 2, 3, 4),
    (0, 1, 2, 3, 0, 2, 4, 6),
    (0, 1, 2, 3, 0, 2, 4, 6),
    (0, 1, 3, 4, 0, 1, 3, 7),
    (0, 2, 3, 4, 0, 2, 3, 4),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 5, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 3, 5),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 1, 2, 3, 6),
    (0, 1, 2, 3, 0, 1, 3, 6),
    (0, 1, 2, 5, 0, 1, 2, 3),
    (0, 1, 3, 5, 0, 1, 2, 3),
    (0, 1, 2, 5, 0, 1, 2, 3)
  ],
  [
    (0, 2, 5, 7, 0, 1, 2, 3),
    (0, 1, 3, 4, 0, 1, 2, 6),
    (0, 1, 2, 3, 0, 2, 4, 7),
    (0, 1, 2, 3, 0, 2, 4, 6),
    (0, 1, 3, 5, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 2, 3, 6),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 4, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 3, 5),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 1, 2, 3, 6),
    (0, 1, 2, 3, 0, 1, 3, 6),
    (0, 1, 2, 3, 0, 1, 2, 6),
    (0, 1, 2, 3, 0, 2, 3, 6),
    (0, 1, 2, 3, 0, 1, 2, 6)
  ],
  [
    (0, 1, 2, 3, 0, 1, 5, 6),
    (0, 1, 2, 6, 0, 2, 5, 6),
    (0, 1, 3, 6, 0, 2, 4, 5),
    (0, 1, 2, 4, 0, 2, 4, 7),
    (0, 1, 2, 3, 0, 1, 3, 5),
    (0, 1, 2, 3, 0, 2, 3, 5),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 2, 4, 6),
    (0, 1, 2, 3, 0, 1, 3, 7),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 5, 1, 2, 3, 5),
    (0, 1, 2, 5, 0, 1, 2, 3),
    (0, 1, 2, 4, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 2, 3, 6),
    (0, 1, 2, 3, 0, 1, 2, 6)
  ],
  [
    (0, 1, 2, 3, 0, 1, 5, 6),
    (0, 1, 2, 3, 0, 2, 5, 6),
    (0, 1, 2, 3, 0, 2, 4, 6),
    (0, 1, 2, 4, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 3, 5),
    (0, 1, 2, 3, 0, 2, 3, 5),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 2, 4, 6),
    (0, 1, 2, 3, 0, 1, 3, 7),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 7, 1, 2, 3, 4),
    (0, 1, 2, 5, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 1, 2, 6),
    (0, 1, 2, 3, 0, 2, 3, 7),
    (0, 1, 2, 3, 0, 1, 2, 4)
  ],
  [
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 2, 3, 4),
    (0, 1, 3, 7, 0, 2, 3, 4),
    (0, 1, 3, 4, 0, 2, 3, 4),
    (0, 1, 2, 3, 0, 1, 2, 6),
    (0, 1, 2, 3, 0, 2, 4, 6),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 2, 3, 4),
    (0, 1, 2, 3, 0, 1, 3, 6),
    (0, 1, 2, 4, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 1, 2, 4, 5),
    (0, 1, 2, 3, 0, 1, 3, 5),
    (0, 1, 2, 3, 0, 1, 3, 4),
    (0, 1, 2, 3, 0, 2, 3, 5),
    (0, 1, 2, 3, 0, 1, 2, 4)
  ],
  [
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 2, 3, 4),
    (0, 1, 3, 4, 0, 1, 2, 3),
    (0, 1, 3, 4, 0, 1, 2, 4),
    (0, 1, 2, 4, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 2, 4, 6),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 2, 3, 4),
    (0, 1, 2, 5, 0, 1, 3, 5),
    (0, 1, 2, 5, 0, 1, 3, 4),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 1, 2, 4, 5),
    (0, 1, 2, 3, 0, 1, 3, 5),
    (0, 1, 2, 3, 0, 1, 3, 4),
    (0, 1, 2, 3, 0, 2, 3, 5),
    (0, 1, 2, 3, 0, 1, 2, 4)
  ],
  [
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 2, 3, 4),
    (0, 1, 2, 3, 0, 2, 3, 5),
    (0, 1, 2, 3, 0, 2, 4, 5),
    (0, 1, 2, 3, 0, 1, 2, 6),
    (0, 1, 2, 4, 0, 2, 3, 4),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 2, 3, 4),
    (0, 1, 2, 3, 0, 1, 3, 6),
    (0, 1, 2, 3, 0, 1, 4, 6),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 4, 1, 2, 4, 5),
    (0, 1, 3, 4, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 1, 3, 4),
    (0, 1, 2, 3, 0, 2, 3, 7),
    (0, 1, 2, 3, 0, 1, 2, 4)
  ],
  [
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 3, 0, 2, 3, 4),
    (0, 1, 2, 3, 0, 2, 3, 5),
    (0, 1, 2, 3, 0, 2, 4, 5),
    (0, 1, 2, 5, 0, 1, 2, 3),
    (0, 1, 2, 4, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 1, 2, 4),
    (0, 1, 2, 3, 0, 2, 3, 4),
    (0, 1, 2, 4, 0, 1, 3, 4),
    (0, 1, 2, 3, 0, 1, 4, 6),
    (0, 1, 2, 3, 0, 1, 2, 3),
    (0, 1, 2, 4, 1, 2, 3, 4),
    (0, 1, 3, 4, 0, 1, 3, 4),
    (0, 1, 2, 3, 0, 1, 3, 4),
    (0, 1, 2, 3, 0, 2, 3, 7)
  ]
]

-- END GENERATED DATA

-- ============================================================================
-- Section 5: Concrete Witness Verification (2c): Dumas & De Groot Min-Adds
-- ============================================================================

def rowU_fn (rows : List PackedRow) (r a : Nat) : Int := rowU (rows.getD r zeroPackedRow) a
def rowV_fn (rows : List PackedRow) (r b : Nat) : Int := rowV (rows.getD r zeroPackedRow) b
def rowW_fn (rows : List PackedRow) (r c : Nat) : Int := rowW (rows.getD r zeroPackedRow) c

def dumasU : Nat → Nat → Int := rowU_fn dumasRows
def dumasV : Nat → Nat → Int := rowV_fn dumasRows
def dumasW8 : Nat → Nat → Int := rowW_fn dumasRows

def dumasU_dyadic (r a : Nat) : DyRat := ⟨dumasU r a, 0⟩
def dumasV_dyadic (r b : Nat) : DyRat := ⟨dumasV r b, 0⟩
def dumasW_dyadic (r c : Nat) : DyRat := ⟨dumasW8 r c, -3⟩

def dumasDeficit (r : Nat) : Int :=
  termDeficit 16 16 16 (dumasU_dyadic r) (dumasV_dyadic r) (dumasW_dyadic r)

theorem dumasRows_len : dumasRows.length = 48 := by rfl
theorem dumasTop8Indices_len : dumasTop8Indices.length = 8 := by rfl
theorem dumasTop8Rows_match :
    dumasTop8Rows = dumasTop8Indices.map (fun r => dumasRows.getD r zeroPackedRow) := by rfl

theorem dumas_k_max_kernel :
    allN 48 (fun r => dumasDeficit r == (dumasWShifts.getD r 0 : Int) &&
      (1 ≤ dumasDeficit r && dumasDeficit r ≤ 3)) &&
    (((List.range 48).filter (fun r => dumasDeficit r == 3)) == dumasTop8Indices) &&
    ((List.range 48).countP (fun r => dumasDeficit r == 1) == 16) &&
    ((List.range 48).countP (fun r => dumasDeficit r == 2) == 24) &&
    ((List.range 48).countP (fun r => dumasDeficit r == 3) == 8) = true := by
  rfl

/-- Concrete certification for `dumas_4x4x4_r48_Q.json`: `k_max = 3`,
    deficit histogram `{1: 16, 2: 24, 3: 8}`, and maximal-deficit indices `[8,11,18,21,24,27,31,34]`. -/
theorem dumas_k_max_eq_3 :
    (∀ r, r < 48 → 1 ≤ dumasDeficit r ∧ dumasDeficit r ≤ 3) ∧
    (List.range 48).filter (fun r => dumasDeficit r == 3) = [8, 11, 18, 21, 24, 27, 31, 34] := by
  have h := dumas_k_max_kernel
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hall := allN_sound 48 _ h.1.1.1.1
  refine ⟨?_, ?_⟩
  · intro r hr
    have hrk := hall r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrk
    exact hrk.2
  · rw [h.1.1.1.2]
    rfl

theorem evalRank1_eq_listSum_rows (rows : List PackedRow) (R : Nat) (hLen : rows.length = R)
    (a b c : Nat) :
    evalRank1 (rowU_fn rows) (rowV_fn rows) (rowW_fn rows) R a b c =
    listSum rows (evalRowPacked a b c) := by
  subst hLen
  unfold evalRank1 rowU_fn rowV_fn rowW_fn evalRowPacked
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, listSum]
    have hShift : ∀ n (f : Nat → Int), sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
      intro n f
      induction n with
      | zero => simp [sumRange]
      | succ k ihk => simp only [sumRange] at ihk ⊢; rw [ihk]; omega
    rw [hShift]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih]

def brent8Packed (a b : Nat) : Nat :=
  if a % 4 == b / 4 then 8 <<< (16 * ((a / 4) * 4 + b % 4)) else 0

def brent8Target (a b : Nat) : Nat × Nat := (brent8Packed a b, 0)

theorem dumasRowsValid : dumasRows.all rowValid16 = true := by rfl
theorem dumasCheck8x : checkAllPacked dumasRows brent8Target = true := by rfl
theorem brent8TargetValid :
    all16 (fun a => all16 (fun b => pairValid16 64 (brent8Target a b))) = true := by rfl
theorem brent8TargetEqBrent :
    all16 (fun a => all16 (fun b => all16 (fun c =>
      ((unpack16 (brent8Target a b).1 c : Int) - (unpack16 (brent8Target a b).2 c : Int)) == 8 * brent4x4 a b c))) = true := by
  rfl

/-- All 4096 entries of `dumas_4x4x4_r48_Q.json` satisfy `8 * sum = 8 * brent4x4` (kernel-checked `by rfl`). -/
theorem dumas_8x_exact :
    ∀ a b c, a < 16 → b < 16 → c < 16 →
      evalRank1 dumasU dumasV dumasW8 48 a b c = 8 * brent4x4 a b c := by
  have hS := checkAllPacked_sound dumasRows brent8Target (by rw [dumasRows_len]; decide)
    dumasRowsValid
    (fun a b ha hb => all16_sound _ (all16_sound _ brent8TargetValid a ha) b hb)
    dumasCheck8x
  intro a b c ha hb hc
  rw [show dumasU = rowU_fn dumasRows from rfl, show dumasV = rowV_fn dumasRows from rfl,
      show dumasW8 = rowW_fn dumasRows from rfl]
  rw [evalRank1_eq_listSum_rows dumasRows 48 dumasRows_len a b c, hS a b c ha hb hc]
  have hB := all16_sound _ (all16_sound _ (all16_sound _ brent8TargetEqBrent a ha) b hb) c hc
  simp only [beq_iff_eq] at hB
  exact hB

-- Top 8 `k_r = 3` primitives `[8, 11, 18, 21, 24, 27, 31, 34]` cancel identically mod 2 across all 4096 entries
def wMod2MaskClean (wp wn : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => wMod2MaskClean wp wn c ||| (((unpack16 wp c + unpack16 wn c) % 2) <<< c)

theorem testBit_wMod2MaskClean (wp wn n c : Nat) (hc : c < n) :
    (wMod2MaskClean wp wn n).testBit c = (((unpack16 wp c + unpack16 wn c) % 2) == 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [wMod2MaskClean, Nat.testBit_or]
    have hBit : (((unpack16 wp k + unpack16 wn k) % 2) <<< k).testBit c =
        if k == c then ((unpack16 wp k + unpack16 wn k) % 2 == 1) else false := by
      cases hmod : (unpack16 wp k + unpack16 wn k) % 2 with
      | zero => simp [Nat.zero_shiftLeft, Nat.zero_testBit]
      | succ m =>
        have h1 : (unpack16 wp k + unpack16 wn k) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hm0 : m = 0 := by omega
        subst hm0
        rw [testBit_one_shiftLeft]
        by_cases hkc : k = c
        · subst hkc; simp
        · have hne : (k == c) = false := beq_false_of_ne hkc
          simp [hne, hkc]
    by_cases hck : c = k
    · subst hck
      have hz : ∀ m, c ≤ m → (wMod2MaskClean wp wn c).testBit m = false := by
        clear ih hBit hc
        induction c with
        | zero => intro m _; simp [wMod2MaskClean, Nat.zero_testBit]
        | succ j ihj =>
          intro m hm
          simp only [wMod2MaskClean, Nat.testBit_or, ihj m (by omega), Bool.false_or]
          have hne : j ≠ m := by omega
          cases hmod2 : (unpack16 wp j + unpack16 wn j) % 2 with
          | zero => simp [Nat.zero_shiftLeft, Nat.zero_testBit]
          | succ m' =>
            have hlt : (unpack16 wp j + unpack16 wn j) % 2 < 2 := Nat.mod_lt _ (by omega)
            have hm0 : m' = 0 := by omega
            subst hm0
            rw [testBit_one_shiftLeft]
            simp [hne]
      rw [hz c (Nat.le_refl c), hBit]
      simp
    · rw [ih (by omega), hBit]
      have hne : (k == c) = false := beq_false_of_ne (by omega)
      simp [hne]

def evalTop8XorClean (a b : Nat) : Nat :=
  listXor dumasTop8Rows (fun row =>
    if ((unpack2 row.uPos a + unpack2 row.uNeg a) % 2 == 1) &&
       ((unpack2 row.vPos b + unpack2 row.vNeg b) % 2 == 1)
    then wMod2MaskClean row.wPos row.wNeg 16
    else 0)

theorem dumasTop8CancelCleanKernel :
    all16 (fun a => all16 (fun b => evalTop8XorClean a b == 0)) = true := by rfl

/-- The top 8 `k_r = 3` primitives `[8, 11, 18, 21, 24, 27, 31, 34]` of `dumas_4x4x4_r48_Q.json`
    cancel identically modulo 2 across all 4096 entries `(a, b, c) in [0..15]^3`. -/
theorem dumas_top8_cancel_mod2 :
    ∀ a b c, a < 16 → b < 16 → c < 16 →
      listSum dumasTop8Indices (fun r => dumasU r a * dumasV r b * dumasW8 r c) % 2 = 0 := by
  intro a b c ha hb hc
  have hKer := all16_sound _ (all16_sound _ dumasTop8CancelCleanKernel a ha) b hb
  simp only [beq_iff_eq] at hKer
  have hBit : bitInt (evalTop8XorClean a b) c = 0 := by
    rw [hKer]; unfold bitInt; simp [Nat.zero_testBit]
  unfold evalTop8XorClean at hBit
  rw [bitInt_listXor_mask, dumasTop8Rows_match, listSum_map] at hBit
  have hCong : listSum dumasTop8Indices (fun r => dumasU r a * dumasV r b * dumasW8 r c) % 2 =
      listSum dumasTop8Indices (fun r =>
        bitInt (if ((unpack2 (dumasRows.getD r zeroPackedRow).uPos a +
                     unpack2 (dumasRows.getD r zeroPackedRow).uNeg a) % 2 == 1) &&
                    ((unpack2 (dumasRows.getD r zeroPackedRow).vPos b +
                     unpack2 (dumasRows.getD r zeroPackedRow).vNeg b) % 2 == 1)
                then wMod2MaskClean (dumasRows.getD r zeroPackedRow).wPos (dumasRows.getD r zeroPackedRow).wNeg 16
                else 0) c) % 2 := by
    apply listSum_mod2_congr
    intro r _
    unfold dumasU dumasV dumasW8 rowU_fn rowV_fn rowW_fn rowU rowV rowW
    let row := dumasRows.getD r zeroPackedRow
    change ((unpack2 row.uPos a : Int) - (unpack2 row.uNeg a : Int)) *
        ((unpack2 row.vPos b : Int) - (unpack2 row.vNeg b : Int)) *
        ((unpack16 row.wPos c : Int) - (unpack16 row.wNeg c : Int)) % 2 =
      bitInt (if ((unpack2 row.uPos a + unpack2 row.uNeg a) % 2 == 1) &&
                 ((unpack2 row.vPos b + unpack2 row.vNeg b) % 2 == 1)
              then wMod2MaskClean row.wPos row.wNeg 16
              else 0) c % 2
    by_cases hu : (unpack2 row.uPos a + unpack2 row.uNeg a) % 2 = 1 <;>
    by_cases hv : (unpack2 row.vPos b + unpack2 row.vNeg b) % 2 = 1
    · have hub : ((unpack2 row.uPos a + unpack2 row.uNeg a) % 2 == 1) = true := beq_iff_eq.mpr hu
      have hvb : ((unpack2 row.vPos b + unpack2 row.vNeg b) % 2 == 1) = true := beq_iff_eq.mpr hv
      simp only [hub, hvb, Bool.and_self, ↓reduceIte]
      unfold bitInt
      rw [testBit_wMod2MaskClean row.wPos row.wNeg 16 c hc]
      have hu1 : ((unpack2 row.uPos a : Int) - (unpack2 row.uNeg a : Int)) % 2 = 1 := by omega
      have hv1 : ((unpack2 row.vPos b : Int) - (unpack2 row.vNeg b : Int)) % 2 = 1 := by omega
      by_cases hw : (unpack16 row.wPos c + unpack16 row.wNeg c) % 2 = 1
      · have hwb : ((unpack16 row.wPos c + unpack16 row.wNeg c) % 2 == 1) = true := beq_iff_eq.mpr hw
        have hw1 : ((unpack16 row.wPos c : Int) - (unpack16 row.wNeg c : Int)) % 2 = 1 := by omega
        rw [mul3_mod2_congr _ 1 _ 1 _ 1 hu1 hv1 hw1, hwb]; rfl
      · have hwb : ((unpack16 row.wPos c + unpack16 row.wNeg c) % 2 == 1) = false := beq_false_of_ne hw
        have hw0 : ((unpack16 row.wPos c : Int) - (unpack16 row.wNeg c : Int)) % 2 = 0 := by omega
        rw [mul3_mod2_congr _ 1 _ 1 _ 0 hu1 hv1 hw0, hwb]; rfl
    · have hvb : ((unpack2 row.vPos b + unpack2 row.vNeg b) % 2 == 1) = false := beq_false_of_ne hv
      simp only [hvb, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have h0 : bitInt 0 c = 0 := by unfold bitInt; simp [Nat.zero_testBit]
      have hv0 : ((unpack2 row.vPos b : Int) - (unpack2 row.vNeg b : Int)) % 2 = 0 := by omega
      rw [h0, mul3_mod2_congr _ ((unpack2 row.uPos a : Int) - unpack2 row.uNeg a) _ 0 _
          ((unpack16 row.wPos c : Int) - unpack16 row.wNeg c) rfl hv0 rfl]
      simp
    · have hub : ((unpack2 row.uPos a + unpack2 row.uNeg a) % 2 == 1) = false := beq_false_of_ne hu
      simp only [hub, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h0 : bitInt 0 c = 0 := by unfold bitInt; simp [Nat.zero_testBit]
      have hu0 : ((unpack2 row.uPos a : Int) - (unpack2 row.uNeg a : Int)) % 2 = 0 := by omega
      rw [h0, mul3_mod2_congr _ 0 _ ((unpack2 row.vPos b : Int) - unpack2 row.vNeg b) _
          ((unpack16 row.wPos c : Int) - unpack16 row.wNeg c) hu0 rfl rfl]
      simp
    · have hub : ((unpack2 row.uPos a + unpack2 row.uNeg a) % 2 == 1) = false := beq_false_of_ne hu
      simp only [hub, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h0 : bitInt 0 c = 0 := by unfold bitInt; simp [Nat.zero_testBit]
      have hu0 : ((unpack2 row.uPos a : Int) - (unpack2 row.uNeg a : Int)) % 2 = 0 := by omega
      rw [h0, mul3_mod2_congr _ 0 _ ((unpack2 row.vPos b : Int) - unpack2 row.vNeg b) _
          ((unpack16 row.wPos c : Int) - unpack16 row.wNeg c) hu0 rfl rfl]
      simp
  rw [hCong]
  exact hBit

-- 2c(ii): De Groot min-adds 4x4x4 rank-48 (`32` k_r=0 integer terms + `16` k_r=2 terms = T_res16)

def degrootIntU : Nat → Nat → Int := rowU_fn degrootInt32Rows
def degrootIntV : Nat → Nat → Int := rowV_fn degrootInt32Rows
def degrootIntW : Nat → Nat → Int := rowW_fn degrootInt32Rows

def degrootResU : Nat → Nat → Int := rowU_fn degrootRes16Rows
def degrootResV2 : Nat → Nat → Int := rowV_fn degrootRes16Rows
def degrootResW2 : Nat → Nat → Int := rowW_fn degrootRes16Rows

def degrootIntDeficit (r : Nat) : Int :=
  termDeficit 16 16 16
    (fun a => ⟨degrootIntU r a, 0⟩)
    (fun b => ⟨degrootIntV r b, 0⟩)
    (fun c => ⟨degrootIntW r c, 0⟩)

def degrootResDeficit (r : Nat) : Int :=
  termDeficit 16 16 16
    (fun a => ⟨degrootResU r a, 0⟩)
    (fun b => ⟨degrootResV2 r b, -1⟩)
    (fun c => ⟨degrootResW2 r c, -1⟩)

theorem degrootInt32Rows_len : degrootInt32Rows.length = 32 := by rfl
theorem degrootRes16Rows_len : degrootRes16Rows.length = 16 := by rfl

theorem degroot_partition_k_r :
    degrootInt32Indices.length = 32 ∧
    degrootRes16Indices.length = 16 ∧
    (∀ r, r < 48 → (degrootInt32Indices.contains r != degrootRes16Indices.contains r) = true) ∧
    (∀ r, r < 32 → degrootIntDeficit r = 0) ∧
    (∀ r, r < 16 → degrootResDeficit r = 2) := by
  have hKer1 : allN 48 (fun r => degrootInt32Indices.contains r != degrootRes16Indices.contains r) = true := by rfl
  have hKer2 : allN 32 (fun r => degrootIntDeficit r == 0) = true := by rfl
  have hKer3 : allN 16 (fun r => degrootResDeficit r == 2) = true := by rfl
  refine ⟨rfl, rfl, allN_sound 48 _ hKer1, ?_, ?_⟩
  · intro r hr; exact beq_iff_eq.mp (allN_sound 32 _ hKer2 r hr)
  · intro r hr; exact beq_iff_eq.mp (allN_sound 16 _ hKer3 r hr)

/-- Exact integer residual tensor `T_res16` (`16 x 16 x 16`). -/
def T_res16 (a b c : Nat) : Int :=
  let (tp, tn) := (tRes16Packed.getD a []).getD b (0, 0)
  (unpack16 tp c : Int) - (unpack16 tn c : Int)

def tRes16x4Target (a b : Nat) : Nat × Nat :=
  let (tp, tn) := (tRes16Packed.getD a []).getD b (0, 0)
  (4 * tp, 4 * tn)

def brent1Packed (a b : Nat) : Nat :=
  if a % 4 == b / 4 then 1 <<< (16 * ((a / 4) * 4 + b % 4)) else 0

def brentMinusRes16Target (a b : Nat) : Nat × Nat :=
  let (tp, tn) := (tRes16Packed.getD a []).getD b (0, 0)
  (brent1Packed a b + tn, tp)

theorem degrootResRowsValid : degrootRes16Rows.all rowValid16 = true := by rfl
theorem degrootIntRowsValid : degrootInt32Rows.all rowValid16 = true := by rfl
theorem degrootResCheck4x : checkAllPacked degrootRes16Rows tRes16x4Target = true := by rfl
theorem degrootIntCheck : checkAllPacked degrootInt32Rows brentMinusRes16Target = true := by rfl
theorem tRes16x4TargetValid :
    all16 (fun a => all16 (fun b => pairValid16 64 (tRes16x4Target a b))) = true := by rfl
theorem brentMinusRes16TargetValid :
    all16 (fun a => all16 (fun b => pairValid16 64 (brentMinusRes16Target a b))) = true := by rfl
theorem tRes16x4TargetEq :
    all16 (fun a => all16 (fun b => all16 (fun c =>
      ((unpack16 (tRes16x4Target a b).1 c : Int) - (unpack16 (tRes16x4Target a b).2 c : Int)) == 4 * T_res16 a b c))) = true := by
  rfl
theorem brentMinusRes16TargetEq :
    all16 (fun a => all16 (fun b => all16 (fun c =>
      ((unpack16 (brentMinusRes16Target a b).1 c : Int) - (unpack16 (brentMinusRes16Target a b).2 c : Int)) ==
      brent4x4 a b c - T_res16 a b c))) = true := by
  rfl

/-- All 4096 entries of the 16 `k_r = 2` terms in `degroot_min_adds_Q` sum to `4 * T_res16` (kernel-checked `by rfl`). -/
theorem degroot_res16_exact :
    ∀ a b c, a < 16 → b < 16 → c < 16 →
      evalRank1 degrootResU degrootResV2 degrootResW2 16 a b c = 4 * T_res16 a b c := by
  have hS := checkAllPacked_sound degrootRes16Rows tRes16x4Target (by rw [degrootRes16Rows_len]; decide)
    degrootResRowsValid
    (fun a b ha hb => all16_sound _ (all16_sound _ tRes16x4TargetValid a ha) b hb)
    degrootResCheck4x
  intro a b c ha hb hc
  rw [show degrootResU = rowU_fn degrootRes16Rows from rfl,
      show degrootResV2 = rowV_fn degrootRes16Rows from rfl,
      show degrootResW2 = rowW_fn degrootRes16Rows from rfl]
  rw [evalRank1_eq_listSum_rows degrootRes16Rows 16 degrootRes16Rows_len a b c, hS a b c ha hb hc]
  have hB := all16_sound _ (all16_sound _ (all16_sound _ tRes16x4TargetEq a ha) b hb) c hc
  simp only [beq_iff_eq] at hB
  exact hB

/-- All 4096 entries of the 32 `k_r = 0` integer terms plus `T_res16` equal `brent4x4` (kernel-checked `by rfl`). -/
theorem degroot_32_plus_res16_eq_brent :
    ∀ a b c, a < 16 → b < 16 → c < 16 →
      evalRank1 degrootIntU degrootIntV degrootIntW 32 a b c + T_res16 a b c = brent4x4 a b c := by
  have hS := checkAllPacked_sound degrootInt32Rows brentMinusRes16Target (by rw [degrootInt32Rows_len]; decide)
    degrootIntRowsValid
    (fun a b ha hb => all16_sound _ (all16_sound _ brentMinusRes16TargetValid a ha) b hb)
    degrootIntCheck
  intro a b c ha hb hc
  rw [show degrootIntU = rowU_fn degrootInt32Rows from rfl,
      show degrootIntV = rowV_fn degrootInt32Rows from rfl,
      show degrootIntW = rowW_fn degrootInt32Rows from rfl]
  rw [evalRank1_eq_listSum_rows degrootInt32Rows 32 degrootInt32Rows_len a b c, hS a b c ha hb hc]
  have hB := all16_sound _ (all16_sound _ (all16_sound _ brentMinusRes16TargetEq a ha) b hb) c hc
  simp only [beq_iff_eq] at hB
  omega

/-- Combined 48-term exact identity: `4 * sum_int32 + sum_res16_2x = 4 * brent4x4`. -/
theorem degroot_4x_exact :
    ∀ a b c, a < 16 → b < 16 → c < 16 →
      4 * evalRank1 degrootIntU degrootIntV degrootIntW 32 a b c +
      evalRank1 degrootResU degrootResV2 degrootResW2 16 a b c = 4 * brent4x4 a b c := by
  intro a b c ha hb hc
  rw [degroot_res16_exact a b c ha hb hc]
  have h := degroot_32_plus_res16_eq_brent a b c ha hb hc
  omega

-- ============================================================================
-- Section 6: Concrete 4x4x4 `2*G_0 mod 2` Slice-Space Rank-1 Obstruction (2d)
-- ============================================================================

-- General Finite Pigeonhole & Slice-Space Rank-1 Obstruction Lemma
theorem inj_lt_surj (n : Nat) :
    ∀ (f : Nat → Nat), (∀ x, x < n → f x < n) →
      (∀ x1 x2, x1 < n → x2 < n → f x1 = f x2 → x1 = x2) →
      ∀ y, y < n → ∃ x, x < n ∧ f x = y := by
  induction n with
  | zero => intro _ _ _ y hy; omega
  | succ k ih =>
    intro f hRng hInj y hy
    have hfn : f k < k + 1 := hRng k (Nat.lt_succ_self k)
    by_cases hfk : f k = k
    · by_cases hyk : y = k
      · subst y; exact ⟨k, Nat.lt_succ_self k, hfk⟩
      · have hy' : y < k := by omega
        have hRng' : ∀ x, x < k → f x < k := by
          intro x hx
          have h1 := hRng x (by omega)
          have hne : f x ≠ k := fun heq => by
            have := hInj x k (by omega) (Nat.lt_succ_self k) (by rw [heq, hfk])
            omega
          omega
        obtain ⟨x, hx, hfx⟩ := ih f hRng' (fun x1 x2 h1 h2 => hInj x1 x2 (by omega) (by omega)) y hy'
        exact ⟨x, by omega, hfx⟩
    · have hfk_lt : f k < k := by omega
      let z := f k
      let g : Nat → Nat := fun x => if f x == k then z else f x
      have hgRng : ∀ x, x < k → g x < k := by
        intro x hx
        dsimp [g]
        by_cases hfx : f x = k
        · simp [hfx, z, hfk_lt]
        · have hne : (f x == k) = false := beq_false_of_ne hfx
          have h1 := hRng x (by omega)
          simp [hne]; omega
      have hgInj : ∀ x1 x2, x1 < k → x2 < k → g x1 = g x2 → x1 = x2 := by
        intro x1 x2 h1 h2 heq
        dsimp [g] at heq
        by_cases e1 : f x1 = k <;> by_cases e2 : f x2 = k
        · exact hInj x1 x2 (by omega) (by omega) (by rw [e1, e2])
        · have eb1 : (f x1 == k) = true := beq_iff_eq.mpr e1
          have eb2 : (f x2 == k) = false := beq_false_of_ne e2
          simp only [eb1, eb2, ↓reduceIte, Bool.false_eq_true] at heq
          have := hInj k x2 (Nat.lt_succ_self k) (by omega) heq
          omega
        · have eb1 : (f x1 == k) = false := beq_false_of_ne e1
          have eb2 : (f x2 == k) = true := beq_iff_eq.mpr e2
          simp only [eb1, eb2, ↓reduceIte, Bool.false_eq_true] at heq
          have := hInj x1 k (by omega) (Nat.lt_succ_self k) heq
          omega
        · have eb1 : (f x1 == k) = false := beq_false_of_ne e1
          have eb2 : (f x2 == k) = false := beq_false_of_ne e2
          simp only [eb1, eb2, ↓reduceIte, Bool.false_eq_true] at heq
          exact hInj x1 x2 (by omega) (by omega) heq
      by_cases hyk : y = k
      · subst y
        obtain ⟨x, hx, hgx⟩ := ih g hgRng hgInj z hfk_lt
        dsimp [g] at hgx
        by_cases hfx : f x = k
        · exact ⟨x, by omega, hfx⟩
        · have hne : (f x == k) = false := beq_false_of_ne hfx
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hgx
          have := hInj x k (by omega) (Nat.lt_succ_self k) hgx
          omega
      · by_cases hyz : y = z
        · subst y; exact ⟨k, Nat.lt_succ_self k, rfl⟩
        · obtain ⟨x, hx, hgx⟩ := ih g hgRng hgInj y (by omega)
          dsimp [g] at hgx
          by_cases hfx : f x = k
          · have hb : (f x == k) = true := beq_iff_eq.mpr hfx
            simp only [hb, ↓reduceIte] at hgx
            exact absurd hgx.symm hyz
          · have hne : (f x == k) = false := beq_false_of_ne hfx
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hgx
            exact ⟨x, by omega, hgx⟩

def sliceComb4 (T : Nat → Nat → Nat → Int) (m j k : Nat) : Int :=
  sumRange 4 (fun i => bitInt m i * T i j k)

def hasZero2x2Minors (M : Nat → Nat → Int) : Prop :=
  ∀ j0 j1 k0 k1, j0 < 4 → j1 < 4 → k0 < 4 → k1 < 4 →
    (M j0 k0 * M j1 k1 - M j0 k1 * M j1 k0) % 2 = 0

theorem outer_hasZero2x2Minors (v w : Nat → Int) :
    hasZero2x2Minors (fun j k => v j * w k) := by
  intro j0 j1 k0 k1 _ _ _ _
  have heq : (v j0 * w k0) * (v j1 * w k1) = (v j0 * w k1) * (v j1 * w k0) := by
    simp only [Int.mul_assoc]
    rw [Int.mul_left_comm (w k0) (v j1) (w k1), Int.mul_comm (w k0) (w k1)]
    rw [← Int.mul_left_comm (w k1) (v j1) (w k0)]
  rw [heq]; simp

theorem hasZero2x2Minors_mod2_congr (M1 M2 : Nat → Nat → Int)
    (h : ∀ j k, j < 4 → k < 4 → M1 j k % 2 = M2 j k % 2)
    (h1 : hasZero2x2Minors M1) : hasZero2x2Minors M2 := by
  intro j0 j1 k0 k1 hj0 hj1 hk0 hk1
  have hm := h1 j0 j1 k0 k1 hj0 hj1 hk0 hk1
  have ha : (M1 j0 k0 * M1 j1 k1) % 2 = (M2 j0 k0 * M2 j1 k1) % 2 :=
    mul_mod2_congr _ _ _ _ (h j0 k0 hj0 hk0) (h j1 k1 hj1 hk1)
  have hb : (M1 j0 k1 * M1 j1 k0) % 2 = (M2 j0 k1 * M2 j1 k0) % 2 :=
    mul_mod2_congr _ _ _ _ (h j0 k1 hj0 hk1) (h j1 k0 hj1 hk0)
  omega

def xorMask4 (n : Nat) (f : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => xorMask4 k f ||| (if f k then 1 <<< k else 0)

theorem xorMask4_lt_pow2 (n : Nat) (f : Nat → Bool) : xorMask4 n f < 2 ^ n := by
  induction n with
  | zero => simp [xorMask4]
  | succ k ih =>
    simp only [xorMask4]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlt1 : xorMask4 k f < 2 ^ (k + 1) := by omega
    have hlt2 : (if f k then 1 <<< k else 0) < 2 ^ (k + 1) := by
      cases f k
      · simp; omega
      · simp only [↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]; omega
    -- Wait: bitwise OR of numbers < 2^(k+1) is < 2^(k+1)!
    -- Actually even simpler: f k -> xorMask4 k f + (1 <<< k), since bit k of xorMask4 k f is 0!
    -- Or prove `a < 2^n → b < 2^n → (a ||| b) < 2^n` by induction on n!
    clear hlt1 hlt2
    have hor : ∀ m a b : Nat, a < 2 ^ m → b < 2 ^ m → (a ||| b) < 2 ^ m := by
      intro m
      induction m with
      | zero => intro a b ha hb; simp at ha hb; subst ha hb; decide
      | succ j ihj =>
        intro a b ha hb
        have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
        have hdiv : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
          apply Nat.eq_of_testBit_eq; intro t
          rw [Nat.testBit_or, ← Nat.testBit_succ a t, ← Nat.testBit_succ b t,
              ← Nat.testBit_succ (a ||| b) t, Nat.testBit_or]
        have hmod : (a ||| b) % 2 < 2 := Nat.mod_lt _ (by omega)
        have := ihj (a / 2) (b / 2) (by omega) (by omega)
        omega
    apply hor (k + 1) (xorMask4 k f) (if f k then 1 <<< k else 0) (by omega)
    cases f k
    · simp; omega
    · simp only [↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]; omega

theorem testBit_xorMask4 (n : Nat) (f : Nat → Bool) (r : Nat) (hr : r < n) :
    (xorMask4 n f).testBit r = f r := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [xorMask4, Nat.testBit_or]
    have hb : (if f k then 1 <<< k else 0).testBit r = if k == r then f k else false := by
      cases f k
      · simp [Nat.zero_testBit]
      · simp only [↓reduceIte, testBit_one_shiftLeft]
        by_cases hkr : k = r
        · subst hkr; simp
        · have hne : (k == r) = false := beq_false_of_ne hkr
          simp [hne, hkr]
    by_cases hrk : r = k
    · subst hrk
      have hz : ∀ m, r ≤ m → (xorMask4 r f).testBit m = false := by
        clear ih hb hr
        induction r with
        | zero => intro m _; simp [xorMask4, Nat.zero_testBit]
        | succ j ihj =>
          intro m hm
          simp only [xorMask4, Nat.testBit_or, ihj m (by omega), Bool.false_or]
          cases f j
          · simp [Nat.zero_testBit]
          · simp only [↓reduceIte]
            rw [testBit_one_shiftLeft]
            have hne : j ≠ m := by omega
            simp [hne]
      rw [hz r (Nat.le_refl r), hb]; simp
    · rw [ih (by omega), hb]
      have hne : (k == r) = false := beq_false_of_ne (by omega)
      simp [hne]

theorem nodup_filter_self {α : Type} (l : List α) (p : α → Bool) (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp [List.nodup_nil]
  | cons x xs ih =>
    simp only [List.nodup_cons] at h
    simp only [List.filter_cons]
    by_cases hx : p x
    · simp only [hx, ↓reduceIte, List.nodup_cons]
      refine ⟨fun hmem => h.1 (List.mem_filter.mp hmem).1, ih h.2⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      exact ih h.2

theorem filter_ne_length_of_mem {α : Type} [DecidableEq α] (s : List α) (x : α)
    (hx : x ∈ s) (hnd : s.Nodup) :
    (s.filter (fun y => decide (y ≠ x))).length + 1 = s.length := by
  induction s with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · have hAll : ∀ y ∈ zs, decide (y ≠ x) = true := by
        intro y hy
        simp only [decide_eq_true_eq]
        intro hyx; subst hyx; exact hnd.1 hy
      have hEq : zs.filter (fun y => decide (y ≠ x)) = zs := by
        clear ih hnd
        induction zs with
        | nil => rfl
        | cons w ws ihw =>
          have hw : decide (w ≠ x) = true := hAll w (by simp)
          simp only [List.filter_cons, hw, ↓reduceIte]
          rw [ihw (fun y hy => hAll y (by simp [hy]))]
      have hf : decide (x ≠ x) = false := by simp
      rw [List.filter_cons, hf]
      simp only [Bool.false_eq_true, ↓reduceIte, hEq, List.length_cons]
    · have hne : z ≠ x := fun hzx => by subst hzx; exact hnd.1 hmem
      simp [hne]
      have := ih hmem hnd.2
      omega

theorem filter_ne_of_not_mem {α : Type} [DecidableEq α] (s : List α) (x : α) (hx : x ∉ s) :
    s.filter (fun y => decide (y ≠ x)) = s := by
  induction s with
  | nil => rfl
  | cons z zs ih =>
    have hzx : z ≠ x := fun h => hx (by simp [h])
    have hnot : x ∉ zs := fun h => hx (by simp [h])
    simp only [List.filter_cons, decide_eq_true_eq.mpr hzx, ↓reduceIte, ih hnot]

theorem listCount_ge_of_distinct4 {α : Type} [DecidableEq α] (l : List α) (P : α → Bool)
    (c0 c1 c2 c3 : α)
    (hm0 : c0 ∈ l) (hm1 : c1 ∈ l) (hm2 : c2 ∈ l) (hm3 : c3 ∈ l)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h03 : c0 ≠ c3)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
    (hp0 : P c0 = true) (hp1 : P c1 = true) (hp2 : P c2 = true) (hp3 : P c3 = true) :
    listCount l P ≥ 4 := by
  have hGen : ∀ (xs : List α) (s : List α),
      (∀ x ∈ s, x ∈ xs ∧ P x = true) → s.Nodup → listCount xs P ≥ s.length := by
    intro xs
    induction xs with
    | nil =>
      intro s hs _
      cases s with
      | nil => simp [listCount]
      | cons y _ => have := (hs y (by simp)).1; simp at this
    | cons x rest ih =>
      intro s hs hnd
      simp only [listCount]
      by_cases hx : P x = true
      · simp only [hx, ↓reduceIte]
        let s' := s.filter (fun y => decide (y ≠ x))
        have hSub : ∀ y ∈ s', y ∈ rest ∧ P y = true := by
          intro y hy
          have hmemF := List.mem_filter.mp hy
          have hne : y ≠ x := decide_eq_true_eq.mp hmemF.2
          have ⟨hm, hp⟩ := hs y hmemF.1
          simp only [List.mem_cons] at hm
          rcases hm with rfl | hm'
          · exact absurd rfl hne
          · exact ⟨hm', hp⟩
        have hnd' : s'.Nodup := nodup_filter_self s _ hnd
        have ih' := ih s' hSub hnd'
        by_cases hxs : x ∈ s
        · have hlen := filter_ne_length_of_mem s x hxs hnd
          change s'.length + 1 = s.length at hlen
          omega
        · have hlen := filter_ne_of_not_mem s x hxs
          change s' = s at hlen
          rw [hlen] at ih'
          omega
      · have hxf : P x = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        apply ih s _ hnd
        intro y hy
        have ⟨hm, hp⟩ := hs y hy
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm'
        · rw [hp] at hx; exact absurd rfl hx
        · exact ⟨hm', hp⟩
  have hnd : [c0, c1, c2, c3].Nodup := by
    simp [List.nodup_cons, h01, h02, h03, h12, h13, h23]
  have hs : ∀ x ∈ [c0, c1, c2, c3], x ∈ l ∧ P x = true := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  have hRes := hGen l [c0, c1, c2, c3] hs hnd
  simpa using hRes

/-- General Slice-Space Rank-1 Obstruction Lemma over `F2`:
    If a `4x4x4` tensor `T` has linearly independent slices `S_0..S_3` over `F2`
    (all 15 nonzero combinations `m in 1..15` are nonzero mod 2) AND fewer than 4
    combinations in `1..15` have all 2x2 minors vanishing mod 2, then NO 4 rank-1
    matrices over `F2` can contain `S_0..S_3` in their span (hence no rank-4
    `F2` decomposition `(U, V, W)` of `T` exists). -/
theorem no_F2_rank4_of_slice_space
    (T : Nat → Nat → Nat → Int)
    (P : Nat → Bool)
    (hP : ∀ m, 1 ≤ m → m < 16 → hasZero2x2Minors (sliceComb4 T m) → P m = true)
    (hIndep : ∀ m, 1 ≤ m → m < 16 → ∃ j k, j < 4 ∧ k < 4 ∧ sliceComb4 T m j k % 2 ≠ 0)
    (hCountLt4 : listCount ((List.range 16).tail) P < 4) :
    ¬ ∃ U V W : Nat → Nat → Int,
      ∀ i j k, i < 4 → j < 4 → k < 4 → evalRank1 U V W 4 i j k % 2 = T i j k % 2 := by
  rintro ⟨U, V, W, hDecomp⟩
  let Φ : Nat → Nat := fun m => xorMask4 4 (fun r => (sumRange 4 (fun i => bitInt m i * U r i)) % 2 == 1)
  have hPhiRng : ∀ m, m < 16 → Φ m < 16 := fun m _ => xorMask4_lt_pow2 4 _
  have hPhiBit : ∀ m r, r < 4 →
      bitInt (Φ m) r = (sumRange 4 (fun i => bitInt m i * U r i)) % 2 := by
    intro m r hr
    unfold Φ
    have htb := testBit_xorMask4 4 (fun r => (sumRange 4 (fun i => bitInt m i * U r i)) % 2 == 1) r hr
    unfold bitInt at htb ⊢
    rw [htb]
    by_cases h1 : (sumRange 4 fun i => (if m.testBit i = true then 1 else 0) * U r i) % 2 = 1
    · have hb : ((sumRange 4 fun i => (if m.testBit i = true then 1 else 0) * U r i) % 2 == 1) = true := beq_iff_eq.mpr h1
      rw [hb]; simp [h1]
    · have hb : ((sumRange 4 fun i => (if m.testBit i = true then 1 else 0) * U r i) % 2 == 1) = false := beq_false_of_ne h1
      rw [hb]; simp; omega
  have hSliceRel : ∀ m j k, j < 4 → k < 4 →
      sliceComb4 T m j k % 2 = sumRange 4 (fun r => bitInt (Φ m) r * (V r j * W r k)) % 2 := by
    intro m j k hj hk
    unfold sliceComb4
    have hCong : sumRange 4 (fun i => bitInt m i * T i j k) % 2 =
        sumRange 4 (fun i => bitInt m i * evalRank1 U V W 4 i j k) % 2 := by
      apply sumRange_mod2_congr; intro i hi
      exact mul_mod2_congr _ _ _ _ rfl (hDecomp i j k hi hj hk).symm
    rw [hCong]
    unfold evalRank1
    have hSwap : sumRange 4 (fun i => bitInt m i * sumRange 4 (fun r => U r i * V r j * W r k)) =
        sumRange 4 (fun r => (sumRange 4 (fun i => bitInt m i * U r i)) * (V r j * W r k)) := by
      rw [sumRange_congr 4 _ (fun i => sumRange 4 (fun r => (bitInt m i * U r i) * (V r j * W r k))) (fun i _ => by
        rw [← sumRange_mul_left]
        apply sumRange_congr; intro r _; simp only [Int.mul_assoc])]
      rw [sumRange_comm]
      apply sumRange_congr; intro r _
      rw [sumRange_mul_right]
    rw [hSwap]
    apply sumRange_mod2_congr; intro r hr
    have hb : (sumRange 4 fun i => bitInt m i * U r i) % 2 = bitInt (Φ m) r % 2 := by
      rw [← hPhiBit m r hr]
      cases bitInt_zero_or_one (Φ m) r with
      | inl h0 => simp [h0]
      | inr h1 => simp [h1]
    exact mul_mod2_congr _ _ _ _ hb rfl
  have hPhiXor : ∀ m1 m2, m1 < 16 → m2 < 16 → Φ (m1 ^^^ m2) = Φ m1 ^^^ Φ m2 := by
    intro m1 m2 _ _
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 4
    · rw [Nat.testBit_xor]
      unfold Φ
      rw [testBit_xorMask4 4 _ r hr, testBit_xorMask4 4 _ r hr, testBit_xorMask4 4 _ r hr]
      have hModXor : ∀ i, i < 4 →
          (bitInt (m1 ^^^ m2) i : Int) % 2 = (bitInt m1 i + bitInt m2 i) % 2 := by
        intro i _
        unfold bitInt
        rw [Nat.testBit_xor]
        cases m1.testBit i <;> cases m2.testBit i <;> simp
      have hSumXor : (sumRange 4 (fun i => bitInt (m1 ^^^ m2) i * U r i)) % 2 =
          (sumRange 4 (fun i => bitInt m1 i * U r i) + sumRange 4 (fun i => bitInt m2 i * U r i)) % 2 := by
        rw [← sumRange_add]
        apply sumRange_mod2_congr; intro i hi
        have h1 : (bitInt (m1 ^^^ m2) i * U r i) % 2 = ((bitInt m1 i + bitInt m2 i) * U r i) % 2 :=
          mul_mod2_congr _ _ _ _ (hModXor i hi) rfl
        rw [h1, Int.add_mul]
      rw [hSumXor]
      cases hA : (sumRange 4 fun i => bitInt m1 i * U r i) % 2 == 1 <;>
      cases hB : (sumRange 4 fun i => bitInt m2 i * U r i) % 2 == 1
      · simp_all; omega
      · simp_all; omega
      · simp_all; omega
      · simp_all; omega
    · have hLt1 := hPhiRng (m1 ^^^ m2) (nat_xor_lt_pow2 4 m1 m2 ‹_› ‹_›)
      have hLt2 := hPhiRng m1 ‹_›
      have hLt3 := hPhiRng m2 ‹_›
      have hF : ∀ x, x < 16 → 4 ≤ r → x.testBit r = false := by
        intro x hx h4
        have : x < 2 ^ r := by
          have hpow : 16 ≤ 2 ^ r := by
            have : 2 ^ 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) h4
            simpa using this
          omega
        exact testBit_lt_pow2_false x r this
      rw [Nat.testBit_xor, hF _ hLt1 (by omega), hF _ hLt2 (by omega), hF _ hLt3 (by omega)]
      rfl
  have hPhiInj : ∀ m1 m2, m1 < 16 → m2 < 16 → Φ m1 = Φ m2 → m1 = m2 := by
    intro m1 m2 hm1 hm2 heq
    have hX0 : Φ (m1 ^^^ m2) = 0 := by
      rw [hPhiXor m1 m2 hm1 hm2, heq, (nat_xor_eq_zero_iff (Φ m2) (Φ m2)).mpr rfl]
    by_cases hne : m1 = m2
    · exact hne
    · have hmxPos : 1 ≤ m1 ^^^ m2 := by
        by_cases h0 : m1 ^^^ m2 = 0
        · exact absurd ((nat_xor_eq_zero_iff m1 m2).mp h0) hne
        · omega
      have hmxLt : m1 ^^^ m2 < 16 := nat_xor_lt_pow2 4 m1 m2 hm1 hm2
      obtain ⟨j, k, hj, hk, hnz⟩ := hIndep (m1 ^^^ m2) hmxPos hmxLt
      rw [hSliceRel (m1 ^^^ m2) j k hj hk, hX0] at hnz
      have h0 : sumRange 4 (fun r => bitInt 0 r * (V r j * W r k)) = 0 := by
        rw [sumRange_congr 4 _ (fun _ => 0) (fun r _ => by unfold bitInt; simp [Nat.zero_testBit]),
            sumRange_zero]
      rw [h0] at hnz
      exact absurd rfl hnz
  have hSurj := inj_lt_surj 16 Φ hPhiRng hPhiInj
  have getPre : ∀ r, r < 4 → ∃ c, 1 ≤ c ∧ c < 16 ∧ Φ c = 1 <<< r ∧ P c = true := by
    intro r hr
    have h1lt : 1 <<< r < 16 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      have : 2 ^ r < 2 ^ 4 := Nat.pow_lt_pow_right (by omega) hr
      simpa using this
    obtain ⟨c, hcLt, hfc⟩ := hSurj (1 <<< r) h1lt
    have hcPos : 1 ≤ c := by
      by_cases h0 : c = 0
      · subst h0
        have hPhi0 : Φ 0 = 0 := by
          unfold Φ
          apply Nat.eq_of_testBit_eq; intro t
          by_cases ht : t < 4
          · rw [testBit_xorMask4 4 _ t ht]
            have hs0 : sumRange 4 (fun i => bitInt 0 i * U t i) = 0 := by
              rw [sumRange_congr 4 _ (fun _ => 0) (fun i _ => by unfold bitInt; simp [Nat.zero_testBit]),
                  sumRange_zero]
            simp [hs0, Nat.zero_testBit]
          · have hLt := hPhiRng 0 (by omega)
            have hpow : 16 ≤ 2 ^ t := by have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ t); simpa using this
            rw [testBit_lt_pow2_false _ t (Nat.lt_of_lt_of_le hLt hpow), Nat.zero_testBit]
        rw [hPhi0] at hfc
        have hOne : (1 <<< r).testBit r = true := by rw [testBit_one_shiftLeft]; simp
        rw [← hfc, Nat.zero_testBit] at hOne
        exact False.elim (Bool.noConfusion hOne)
      · omega
    have hMin : hasZero2x2Minors (sliceComb4 T c) := by
      apply hasZero2x2Minors_mod2_congr (fun j k => V r j * W r k) (sliceComb4 T c)
      · intro j k hj hk
        rw [hSliceRel c j k hj hk, hfc]
        have hEq1 : sumRange 4 (fun s => bitInt (1 <<< r) s * (V s j * W s k)) =
            sumRange 4 (fun s => if s == r then V s j * W s k else 0) := by
          apply sumRange_congr; intro s _
          unfold bitInt
          rw [testBit_one_shiftLeft]
          by_cases hsr : s = r
          · subst hsr; simp
          · have hne : (s == r) = false := beq_false_of_ne hsr
            have hne2 : r ≠ s := fun h => hsr h.symm
            simp [hne, hne2]
        rw [hEq1, sumRange_ite_single 4 r hr]
      · exact outer_hasZero2x2Minors (V r) (W r)
    exact ⟨c, hcPos, hcLt, hfc, hP c hcPos hcLt hMin⟩
  obtain ⟨c0, hc0_1, hc0_2, hfc0, hp0⟩ := getPre 0 (by omega)
  obtain ⟨c1, hc1_1, hc1_2, hfc1, hp1⟩ := getPre 1 (by omega)
  obtain ⟨c2, hc2_1, hc2_2, hfc2, hp2⟩ := getPre 2 (by omega)
  obtain ⟨c3, hc3_1, hc3_2, hfc3, hp3⟩ := getPre 3 (by omega)
  have hmem : ∀ c, 1 ≤ c → c < 16 → c ∈ (List.range 16).tail := by
    intro c hc1 hc2
    have h16 : (List.range 16).tail = [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := rfl
    rw [h16]
    rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨
                       c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hne : ∀ x y a b : Nat, a < 4 → b < 4 → a ≠ b → Φ x = 1 <<< a → Φ y = 1 <<< b → x ≠ y := by
    intro x y a b _ _ hab hfx hfy hxy
    rw [hxy, hfy] at hfx
    have hbit := congrArg (fun z => z.testBit a) hfx
    rw [testBit_one_shiftLeft, testBit_one_shiftLeft] at hbit
    rw [decide_eq_true rfl] at hbit
    exact hab (of_decide_eq_true hbit).symm
  have hGe4 := listCount_ge_of_distinct4 (List.range 16).tail P c0 c1 c2 c3
    (hmem c0 hc0_1 hc0_2) (hmem c1 hc1_1 hc1_2) (hmem c2 hc2_1 hc2_2) (hmem c3 hc3_1 hc3_2)
    (hne c0 c1 0 1 (by omega) (by omega) (by omega) hfc0 hfc1)
    (hne c0 c2 0 2 (by omega) (by omega) (by omega) hfc0 hfc2)
    (hne c0 c3 0 3 (by omega) (by omega) (by omega) hfc0 hfc3)
    (hne c1 c2 1 2 (by omega) (by omega) (by omega) hfc1 hfc2)
    (hne c1 c3 1 3 (by omega) (by omega) (by omega) hfc1 hfc3)
    (hne c2 c3 2 3 (by omega) (by omega) (by omega) hfc2 hfc3)
    hp0 hp1 hp2 hp3
  omega

-- Concrete 2*G_0 instantiation

def g0U : Nat → Nat → Int := rowU_fn g0Rows
def g0V2 : Nat → Nat → Int := rowV_fn g0Rows
def g0W2 : Nat → Nat → Int := rowW_fn g0Rows

def T_2G0_16_dbl (a b c : Nat) : Int := evalRank1 g0U g0V2 g0W2 4 a b c
def T_2G0_16 (a b c : Nat) : Int := T_2G0_16_dbl a b c / 2

def evalG0XorClean (a b : Nat) : Nat :=
  listXor g0Rows (fun row =>
    if ((unpack2 row.uPos a + unpack2 row.uNeg a) % 2 == 1) &&
       ((unpack2 row.vPos b + unpack2 row.vNeg b) % 2 == 1)
    then wMod2MaskClean row.wPos row.wNeg 16
    else 0)

theorem g0Rows_len : g0Rows.length = 4 := by rfl
theorem g0EvenKernel : all16 (fun a => all16 (fun b => evalG0XorClean a b == 0)) = true := by rfl

/-- All 4096 entries of `∑_{r ∈ [3,16,33,39]} U * (2*V) * (2*W)` are even,
    hence `2*G_0 = (∑ U * V2 * W2) / 2` is an exact integer `16x16x16` tensor. -/
theorem twoG0_even_before_div2 :
    ∀ a b c, a < 16 → b < 16 → c < 16 → 2 * T_2G0_16 a b c = T_2G0_16_dbl a b c := by
  intro a b c ha hb hc
  have hKer := all16_sound _ (all16_sound _ g0EvenKernel a ha) b hb
  simp only [beq_iff_eq] at hKer
  have hBit : bitInt (evalG0XorClean a b) c = 0 := by
    rw [hKer]; unfold bitInt; simp [Nat.zero_testBit]
  unfold evalG0XorClean at hBit
  rw [bitInt_listXor_mask] at hBit
  have hMod0 : T_2G0_16_dbl a b c % 2 = 0 := by
    unfold T_2G0_16_dbl
    rw [show g0U = rowU_fn g0Rows from rfl, show g0V2 = rowV_fn g0Rows from rfl,
        show g0W2 = rowW_fn g0Rows from rfl]
    rw [evalRank1_eq_listSum_rows g0Rows 4 g0Rows_len a b c]
    have hCong : listSum g0Rows (evalRowPacked a b c) % 2 =
        listSum g0Rows (fun row =>
          bitInt (if ((unpack2 row.uPos a + unpack2 row.uNeg a) % 2 == 1) &&
                     ((unpack2 row.vPos b + unpack2 row.vNeg b) % 2 == 1)
                  then wMod2MaskClean row.wPos row.wNeg 16
                  else 0) c) % 2 := by
      apply listSum_mod2_congr
      intro row _
      unfold evalRowPacked rowU rowV rowW
      by_cases hu : (unpack2 row.uPos a + unpack2 row.uNeg a) % 2 = 1 <;>
      by_cases hv : (unpack2 row.vPos b + unpack2 row.vNeg b) % 2 = 1
      · have hub : ((unpack2 row.uPos a + unpack2 row.uNeg a) % 2 == 1) = true := beq_iff_eq.mpr hu
        have hvb : ((unpack2 row.vPos b + unpack2 row.vNeg b) % 2 == 1) = true := beq_iff_eq.mpr hv
        simp only [hub, hvb, Bool.and_self, ↓reduceIte]
        unfold bitInt
        rw [testBit_wMod2MaskClean row.wPos row.wNeg 16 c hc]
        have hu1 : ((unpack2 row.uPos a : Int) - (unpack2 row.uNeg a : Int)) % 2 = 1 := by omega
        have hv1 : ((unpack2 row.vPos b : Int) - (unpack2 row.vNeg b : Int)) % 2 = 1 := by omega
        by_cases hw : (unpack16 row.wPos c + unpack16 row.wNeg c) % 2 = 1
        · have hwb : ((unpack16 row.wPos c + unpack16 row.wNeg c) % 2 == 1) = true := beq_iff_eq.mpr hw
          have hw1 : ((unpack16 row.wPos c : Int) - (unpack16 row.wNeg c : Int)) % 2 = 1 := by omega
          rw [mul3_mod2_congr _ 1 _ 1 _ 1 hu1 hv1 hw1, hwb]; rfl
        · have hwb : ((unpack16 row.wPos c + unpack16 row.wNeg c) % 2 == 1) = false := beq_false_of_ne hw
          have hw0 : ((unpack16 row.wPos c : Int) - (unpack16 row.wNeg c : Int)) % 2 = 0 := by omega
          rw [mul3_mod2_congr _ 1 _ 1 _ 0 hu1 hv1 hw0, hwb]; rfl
      · have hvb : ((unpack2 row.vPos b + unpack2 row.vNeg b) % 2 == 1) = false := beq_false_of_ne hv
        simp only [hvb, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have h0 : bitInt 0 c = 0 := by unfold bitInt; simp [Nat.zero_testBit]
        have hv0 : ((unpack2 row.vPos b : Int) - (unpack2 row.vNeg b : Int)) % 2 = 0 := by omega
        rw [h0, mul3_mod2_congr _ ((unpack2 row.uPos a : Int) - unpack2 row.uNeg a) _ 0 _
            ((unpack16 row.wPos c : Int) - unpack16 row.wNeg c) rfl hv0 rfl]
        simp
      · have hub : ((unpack2 row.uPos a + unpack2 row.uNeg a) % 2 == 1) = false := beq_false_of_ne hu
        simp only [hub, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have h0 : bitInt 0 c = 0 := by unfold bitInt; simp [Nat.zero_testBit]
        have hu0 : ((unpack2 row.uPos a : Int) - (unpack2 row.uNeg a : Int)) % 2 = 0 := by omega
        rw [h0, mul3_mod2_congr _ 0 _ ((unpack2 row.vPos b : Int) - unpack2 row.vNeg b) _
            ((unpack16 row.wPos c : Int) - unpack16 row.wNeg c) hu0 rfl rfl]
        simp
      · have hub : ((unpack2 row.uPos a + unpack2 row.uNeg a) % 2 == 1) = false := beq_false_of_ne hu
        simp only [hub, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have h0 : bitInt 0 c = 0 := by unfold bitInt; simp [Nat.zero_testBit]
        have hu0 : ((unpack2 row.uPos a : Int) - (unpack2 row.uNeg a : Int)) % 2 = 0 := by omega
        rw [h0, mul3_mod2_congr _ 0 _ ((unpack2 row.vPos b : Int) - unpack2 row.vNeg b) _
            ((unpack16 row.wPos c : Int) - unpack16 row.wNeg c) hu0 rfl rfl]
        simp
    rw [hCong]; exact hBit
  unfold T_2G0_16; omega

def matLookup (M : List (List Int)) (i a : Nat) : Int := (M.getD i []).getD a 0

def PA0 : Nat → Nat → Int := matLookup PA0Mat
def PB0 : Nat → Nat → Int := matLookup PB0Mat
def PC0 : Nat → Nat → Int := matLookup PC0Mat

def T4_2G0 (i j k : Nat) : Int := ((T4_2G0Data.getD i []).getD j []).getD k 0

theorem proj2G0_kernel :
    allN 4 (fun i => allN 4 (fun j => allN 4 (fun k =>
      evalRank1 (matMulRow 16 PA0 g0U) (matMulRow 16 PB0 g0V2) (matMulRow 16 PC0 g0W2) 4 i j k ==
      2 * T4_2G0 i j k))) = true := by rfl

/-- Exact 4x4x4 Tucker projection of `2*G_0^{16}` equals `T4_2G0` from `res16_analysis.json`. -/
theorem proj_2G0_eq_T4 :
    ∀ i j k, i < 4 → j < 4 → k < 4 →
      tuckerProj 16 16 16 PA0 PB0 PC0 T_2G0_16 i j k = T4_2G0 i j k := by
  intro i j k hi hj hk
  have hKer := allN_sound 4 _ (allN_sound 4 _ (allN_sound 4 _ proj2G0_kernel i hi) j hj) k hk
  simp only [beq_iff_eq] at hKer
  have hScale : 2 * tuckerProj 16 16 16 PA0 PB0 PC0 T_2G0_16 i j k = 2 * T4_2G0 i j k := by
    rw [tuckerProj_scale_left]
    rw [tuckerProj_congr 16 16 16 PA0 PB0 PC0 _ T_2G0_16_dbl (fun a b c ha hb hc => twoG0_even_before_div2 a b c ha hb hc)]
    unfold T_2G0_16_dbl
    rw [tuckerProj_evalRank1]
    exact hKer
  omega

def hasZero2x2MinorsBool (M : Nat → Nat → Int) : Bool :=
  allN 4 (fun j0 => allN 4 (fun j1 => allN 4 (fun k0 => allN 4 (fun k1 =>
    (M j0 k0 * M j1 k1 - M j0 k1 * M j1 k0) % 2 == 0))))

def isSliceNonzeroBool (M : Nat → Nat → Int) : Bool :=
  !allN 4 (fun j => allN 4 (fun k => M j k % 2 == 0))

theorem twoG0_slice_indep_kernel :
    ((List.range 16).tail.all (fun m => isSliceNonzeroBool (sliceComb4 T4_2G0 m))) = true := by rfl

theorem twoG0_rank1_count_kernel :
    ((List.range 16).tail.countP (fun m => hasZero2x2MinorsBool (sliceComb4 T4_2G0 m))) = 1 := by rfl

/-- Concrete certification: the 4 slices `S0..S3` of `2*G_0` over `F2` are linearly independent
    (all 15 nonzero combinations in `span(S0..S3)` are nonzero mod 2). -/
theorem twoG0_slices_F2_indep :
    ∀ m, 1 ≤ m → m < 16 → ∃ j k, j < 4 ∧ k < 4 ∧ sliceComb4 T4_2G0 m j k % 2 ≠ 0 := by
  have hKer := twoG0_slice_indep_kernel
  rw [List.all_eq_true] at hKer
  intro m hm1 hm2
  have hmem : m ∈ (List.range 16).tail := by
    have h16 : (List.range 16).tail = [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := rfl
    rw [h16]
    rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨
        m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  have hnz := hKer m hmem
  unfold isSliceNonzeroBool at hnz
  simp only [Bool.not_eq_true'] at hnz
  apply Classical.byContradiction
  intro hAll0
  have hall : allN 4 (fun j => allN 4 (fun k => sliceComb4 T4_2G0 m j k % 2 == 0)) = true := by
    rw [allN_iff]
    intro j hj
    rw [allN_iff]
    intro k hk
    apply beq_iff_eq.mpr
    apply Classical.byContradiction
    intro hne
    exact hAll0 ⟨j, k, hj, hk, hne⟩
  rw [hall] at hnz; exact Bool.noConfusion hnz

/-- Concrete certification: only `<= 1` (`= 1`) nonzero linear combination in the 15 nonzero
    vectors of `span(S0..S3)` of `2*G_0 mod 2` has `F2` matrix rank `1`. -/
theorem twoG0_span_rank1_le_one :
    listCount (List.range 16).tail (fun m => hasZero2x2MinorsBool (sliceComb4 T4_2G0 m)) ≤ 1 := by
  have hEq : ∀ (l : List Nat) (p : Nat → Bool), listCount l p = l.countP p := by
    intro l p
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [listCount, List.countP_cons]
      cases p x <;> simp [ih] <;> omega
  rw [hEq, twoG0_rank1_count_kernel]
  omega

/-- No 4 rank-1 matrices over `F2` can contain `S0..S3` of `2*G_0 mod 2` in their span;
    hence `2*G_0` (compressed `4x4x4` `T4_2G0`) admits no rank-4 decomposition over `F2`. -/
theorem no_F2_rank4_decomp_2G0 :
    ¬ ∃ U V W : Nat → Nat → Int,
      ∀ i j k, i < 4 → j < 4 → k < 4 → evalRank1 U V W 4 i j k % 2 = T4_2G0 i j k % 2 := by
  apply no_F2_rank4_of_slice_space T4_2G0 (fun m => hasZero2x2MinorsBool (sliceComb4 T4_2G0 m))
  · intro m _ _ hMin
    unfold hasZero2x2MinorsBool
    rw [allN_iff]; intro j0 hj0
    rw [allN_iff]; intro j1 hj1
    rw [allN_iff]; intro k0 hk0
    rw [allN_iff]; intro k1 hk1
    exact beq_iff_eq.mpr (hMin j0 j1 k0 k1 hj0 hj1 hk0 hk1)
  · exact twoG0_slices_F2_indep
  · have := twoG0_span_rank1_le_one; omega

/-- Both `rank_F2(2*G_0 mod 2) >= 5` and `rank_Z(2*G_0) >= 5` on `4x4x4` `T4_2G0`
    and on the full `16x16x16` subtensor `T_2G0_16` via Tucker projection. -/
theorem rank_F2_and_Z_2G0_ge_5 :
    (∀ R, R ≤ 4 → ¬ ∃ U V W : Nat → Nat → Int,
      ∀ i j k, i < 4 → j < 4 → k < 4 → evalRank1 U V W R i j k % 2 = T4_2G0 i j k % 2) ∧
    (∀ R, R ≤ 4 → ¬ ∃ U V W : Nat → Nat → Int,
      ∀ a b c, a < 16 → b < 16 → c < 16 → evalRank1 U V W R a b c % 2 = T_2G0_16 a b c % 2) ∧
    (∀ R, R ≤ 4 → ¬ ∃ U V W : Nat → Nat → Int,
      ∀ a b c, a < 16 → b < 16 → c < 16 → evalRank1 U V W R a b c = T_2G0_16 a b c) := by
  have hT4 : ∀ R, R ≤ 4 → ¬ ∃ U V W : Nat → Nat → Int,
      ∀ i j k, i < 4 → j < 4 → k < 4 → evalRank1 U V W R i j k % 2 = T4_2G0 i j k % 2 := by
    intro R hR ⟨U, V, W, hDecomp⟩
    apply no_F2_rank4_decomp_2G0
    refine ⟨fun r a => if r < R then U r a else 0,
            fun r b => if r < R then V r b else 0,
            fun r c => if r < R then W r c else 0, ?_⟩
    intro i j k hi hj hk
    rw [evalRank1_pad_zero U V W R 4 hR i j k]
    exact hDecomp i j k hi hj hk
  have h16 := fun R hR => rank_lb_of_tucker_proj 16 16 16 4 4 4 R PA0 PB0 PC0 T_2G0_16 T4_2G0
    proj_2G0_eq_T4 (hT4 R hR)
  exact ⟨hT4, fun R hR => (h16 R hR).1, fun R hR => (h16 R hR).2⟩

-- ============================================================================
-- Section 7: Concrete 8x8x8 `T_8` Rank >= 4 Slices & Griesmer Bound (2e)
-- ============================================================================

-- General 4x4 determinant multilinearity & 4-into-3 pigeonhole lemma

def det2 (a0 a1 b0 b1 : Int) : Int := a0 * b1 - a1 * b0

def det4 (r0 r1 r2 r3 : Nat → Int) : Int :=
  det2 (r0 0) (r0 1) (r1 0) (r1 1) * det2 (r2 2) (r2 3) (r3 2) (r3 3) -
  det2 (r0 0) (r0 2) (r1 0) (r1 2) * det2 (r2 1) (r2 3) (r3 1) (r3 3) +
  det2 (r0 0) (r0 3) (r1 0) (r1 3) * det2 (r2 1) (r2 2) (r3 1) (r3 2) +
  det2 (r0 1) (r0 2) (r1 1) (r1 2) * det2 (r2 0) (r2 3) (r3 0) (r3 3) -
  det2 (r0 1) (r0 3) (r1 1) (r1 3) * det2 (r2 0) (r2 2) (r3 0) (r3 2) +
  det2 (r0 2) (r0 3) (r1 2) (r1 3) * det2 (r2 0) (r2 1) (r3 0) (r3 1)

theorem det2_neg_swap (a0 a1 b0 b1 : Int) : det2 b0 b1 a0 a1 = - det2 a0 a1 b0 b1 := by
  simp only [det2]; rw [Int.mul_comm b0 a1, Int.mul_comm b1 a0]; omega

theorem det2_add_left (a0 a1 b0 b1 x0 x1 : Int) :
    det2 (a0 + b0) (a1 + b1) x0 x1 = det2 a0 a1 x0 x1 + det2 b0 b1 x0 x1 := by
  simp only [det2, Int.add_mul]; omega

theorem det2_smul_left (c a0 a1 x0 x1 : Int) :
    det2 (c * a0) (c * a1) x0 x1 = c * det2 a0 a1 x0 x1 := by
  simp only [det2, Int.mul_sub, Int.mul_assoc]

theorem det4_swap01 (r0 r1 r2 r3 : Nat → Int) : det4 r1 r0 r2 r3 = - det4 r0 r1 r2 r3 := by
  unfold det4
  rw [det2_neg_swap (r0 0) (r0 1), det2_neg_swap (r0 0) (r0 2), det2_neg_swap (r0 0) (r0 3),
      det2_neg_swap (r0 1) (r0 2), det2_neg_swap (r0 1) (r0 3), det2_neg_swap (r0 2) (r0 3)]
  simp only [Int.neg_mul]; omega

theorem det4_swap23 (r0 r1 r2 r3 : Nat → Int) : det4 r0 r1 r3 r2 = - det4 r0 r1 r2 r3 := by
  unfold det4
  rw [det2_neg_swap (r2 2) (r2 3), det2_neg_swap (r2 1) (r2 3), det2_neg_swap (r2 1) (r2 2),
      det2_neg_swap (r2 0) (r2 3), det2_neg_swap (r2 0) (r2 2), det2_neg_swap (r2 0) (r2 1)]
  simp only [Int.mul_neg]; omega

theorem pair2_expand (a0 a1 b0 b1 c2 c3 d2 d3 : Int) :
    (a0 * b1 - a1 * b0) * (c2 * d3 - c3 * d2) =
    a0 * (b1 * (c2 * d3)) - a0 * (b1 * (c3 * d2)) - a1 * (b0 * (c2 * d3)) + a1 * (b0 * (c3 * d2)) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]; omega

theorem pair2_expand_swap12 (a0 a1 c0 c1 b2 b3 d2 d3 : Int) :
    (a0 * c1 - a1 * c0) * (b2 * d3 - b3 * d2) =
    a0 * (b2 * (c1 * d3)) - a0 * (b3 * (c1 * d2)) - a1 * (b2 * (c0 * d3)) + a1 * (b3 * (c0 * d2)) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
  rw [Int.mul_left_comm c1 b2 d3, Int.mul_left_comm c1 b3 d2,
      Int.mul_left_comm c0 b2 d3, Int.mul_left_comm c0 b3 d2]
  omega

theorem det4_swap12 (r0 r1 r2 r3 : Nat → Int) : det4 r0 r2 r1 r3 = - det4 r0 r1 r2 r3 := by
  unfold det4 det2
  rw [pair2_expand, pair2_expand, pair2_expand, pair2_expand, pair2_expand, pair2_expand]
  rw [pair2_expand_swap12, pair2_expand_swap12, pair2_expand_swap12,
      pair2_expand_swap12, pair2_expand_swap12, pair2_expand_swap12]
  omega

theorem det4_same01 (x r2 r3 : Nat → Int) : det4 x x r2 r3 = 0 := by
  have := det4_swap01 x x r2 r3; omega
theorem det4_same23 (r0 r1 x : Nat → Int) : det4 r0 r1 x x = 0 := by
  have := det4_swap23 r0 r1 x x; omega
theorem det4_same12 (r0 x r3 : Nat → Int) : det4 r0 x x r3 = 0 := by
  have := det4_swap12 r0 x x r3; omega
theorem det4_same02 (x r1 r3 : Nat → Int) : det4 x r1 x r3 = 0 := by
  have h := det4_swap01 x r1 x r3; rw [det4_same12] at h; omega
theorem det4_same13 (r0 x r2 : Nat → Int) : det4 r0 x r2 x = 0 := by
  have h := det4_swap12 r0 x r2 x; rw [det4_same23] at h; omega
theorem det4_same03 (x r1 r2 : Nat → Int) : det4 x r1 r2 x = 0 := by
  have h := det4_swap01 x r1 r2 x; rw [det4_same13] at h; omega

theorem det4_zero0 (r1 r2 r3 : Nat → Int) : det4 (fun _ => 0) r1 r2 r3 = 0 := by
  simp [det4, det2]
theorem det4_zero1 (r0 r2 r3 : Nat → Int) : det4 r0 (fun _ => 0) r2 r3 = 0 := by
  have h := det4_swap01 r0 (fun _ => 0) r2 r3; rw [det4_zero0] at h; omega
theorem det4_zero2 (r0 r1 r3 : Nat → Int) : det4 r0 r1 (fun _ => 0) r3 = 0 := by
  have h := det4_swap12 r0 r1 (fun _ => 0) r3; rw [det4_zero1] at h; omega
theorem det4_zero3 (r0 r1 r2 : Nat → Int) : det4 r0 r1 r2 (fun _ => 0) = 0 := by
  have h := det4_swap23 r0 r1 r2 (fun _ => 0); rw [det4_zero2] at h; omega

theorem det4_add0 (a b r1 r2 r3 : Nat → Int) :
    det4 (fun j => a j + b j) r1 r2 r3 = det4 a r1 r2 r3 + det4 b r1 r2 r3 := by
  unfold det4
  rw [det2_add_left, det2_add_left, det2_add_left, det2_add_left, det2_add_left, det2_add_left]
  simp only [Int.add_mul]; omega

theorem det4_smul0 (c : Int) (a r1 r2 r3 : Nat → Int) :
    det4 (fun j => c * a j) r1 r2 r3 = c * det4 a r1 r2 r3 := by
  unfold det4
  rw [det2_smul_left, det2_smul_left, det2_smul_left, det2_smul_left, det2_smul_left, det2_smul_left]
  simp only [Int.mul_assoc, Int.mul_add, Int.mul_sub]

theorem det4_add1 (r0 a b r2 r3 : Nat → Int) :
    det4 r0 (fun j => a j + b j) r2 r3 = det4 r0 a r2 r3 + det4 r0 b r2 r3 := by
  have h1 := det4_swap01 r0 (fun j => a j + b j) r2 r3
  have h2 := det4_swap01 r0 a r2 r3
  have h3 := det4_swap01 r0 b r2 r3
  rw [det4_add0] at h1
  omega

theorem det4_smul1 (c : Int) (r0 a r2 r3 : Nat → Int) :
    det4 r0 (fun j => c * a j) r2 r3 = c * det4 r0 a r2 r3 := by
  have h1 := det4_swap01 r0 (fun j => c * a j) r2 r3
  have h2 := det4_swap01 r0 a r2 r3
  rw [det4_smul0] at h1
  rw [h2, Int.mul_neg] at h1
  omega

theorem det4_add2 (r0 r1 a b r3 : Nat → Int) :
    det4 r0 r1 (fun j => a j + b j) r3 = det4 r0 r1 a r3 + det4 r0 r1 b r3 := by
  have h1 := det4_swap12 r0 r1 (fun j => a j + b j) r3
  have h2 := det4_swap12 r0 r1 a r3
  have h3 := det4_swap12 r0 r1 b r3
  rw [det4_add1] at h1
  omega

theorem det4_smul2 (c : Int) (r0 r1 a r3 : Nat → Int) :
    det4 r0 r1 (fun j => c * a j) r3 = c * det4 r0 r1 a r3 := by
  have h1 := det4_swap12 r0 r1 (fun j => c * a j) r3
  have h2 := det4_swap12 r0 r1 a r3
  rw [det4_smul1] at h1
  rw [h2, Int.mul_neg] at h1
  omega

theorem det4_add3 (r0 r1 r2 a b : Nat → Int) :
    det4 r0 r1 r2 (fun j => a j + b j) = det4 r0 r1 r2 a + det4 r0 r1 r2 b := by
  have h1 := det4_swap23 r0 r1 r2 (fun j => a j + b j)
  have h2 := det4_swap23 r0 r1 r2 a
  have h3 := det4_swap23 r0 r1 r2 b
  rw [det4_add2] at h1
  omega

theorem det4_smul3 (c : Int) (r0 r1 r2 a : Nat → Int) :
    det4 r0 r1 r2 (fun j => c * a j) = c * det4 r0 r1 r2 a := by
  have h1 := det4_swap23 r0 r1 r2 (fun j => c * a j)
  have h2 := det4_swap23 r0 r1 r2 a
  rw [det4_smul2] at h1
  rw [h2, Int.mul_neg] at h1
  omega

theorem det4_listSum0 {α : Type} (l : List α) (f : α → Nat → Int) (r1 r2 r3 : Nat → Int) :
    det4 (fun j => listSum l (fun x => f x j)) r1 r2 r3 =
    listSum l (fun x => det4 (f x) r1 r2 r3) := by
  induction l with
  | nil => simp [listSum, det4_zero0]
  | cons x xs ih => simp only [listSum]; rw [det4_add0, ih]

theorem det4_listSum1 {α : Type} (l : List α) (r0 : Nat → Int) (f : α → Nat → Int) (r2 r3 : Nat → Int) :
    det4 r0 (fun j => listSum l (fun x => f x j)) r2 r3 =
    listSum l (fun x => det4 r0 (f x) r2 r3) := by
  induction l with
  | nil => simp [listSum, det4_zero1]
  | cons x xs ih => simp only [listSum]; rw [det4_add1, ih]

theorem det4_listSum2 {α : Type} (l : List α) (r0 r1 : Nat → Int) (f : α → Nat → Int) (r3 : Nat → Int) :
    det4 r0 r1 (fun j => listSum l (fun x => f x j)) r3 =
    listSum l (fun x => det4 r0 r1 (f x) r3) := by
  induction l with
  | nil => simp [listSum, det4_zero2]
  | cons x xs ih => simp only [listSum]; rw [det4_add2, ih]

theorem det4_listSum3 {α : Type} (l : List α) (r0 r1 r2 : Nat → Int) (f : α → Nat → Int) :
    det4 r0 r1 r2 (fun j => listSum l (fun x => f x j)) =
    listSum l (fun x => det4 r0 r1 r2 (f x)) := by
  induction l with
  | nil => simp [listSum, det4_zero3]
  | cons x xs ih => simp only [listSum]; rw [det4_add3, ih]

theorem pigeonhole2 {α : Type} {p q x1 x2 x3 : α}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (h1 : x1 = p ∨ x1 = q) (h2 : x2 = p ∨ x2 = q) (h3 : x3 = p ∨ x3 = q) : False := by
  rcases h1 with rfl | rfl
  · rcases h2 with h | rfl
    · exact h12 h.symm
    · rcases h3 with h | h
      · exact h13 h.symm
      · exact h23 h.symm
  · rcases h2 with rfl | h
    · rcases h3 with h | h
      · exact h23 h.symm
      · exact h13 h.symm
    · exact h12 h.symm

theorem list_len_le3_pigeonhole {α : Type} (l : List α) (hl : l.length ≤ 3)
    (x0 x1 x2 x3 : α) (hx0 : x0 ∈ l) (hx1 : x1 ∈ l) (hx2 : x2 ∈ l) (hx3 : x3 ∈ l) :
    x0 = x1 ∨ x0 = x2 ∨ x0 = x3 ∨ x1 = x2 ∨ x1 = x3 ∨ x2 = x3 := by
  classical
  by_cases h01 : x0 = x1; · exact Or.inl h01
  by_cases h02 : x0 = x2; · exact Or.inr (Or.inl h02)
  by_cases h03 : x0 = x3; · exact Or.inr (Or.inr (Or.inl h03))
  by_cases h12 : x1 = x2; · exact Or.inr (Or.inr (Or.inr (Or.inl h12)))
  by_cases h13 : x1 = x3; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))
  by_cases h23 : x2 = x3; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h23))))
  exfalso
  match l with
  | [] => simp at hx0
  | [_] => simp at hx0 hx1; exact h01 (hx0.trans hx1.symm)
  | [a, b] =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx0 hx1 hx2
    exact pigeonhole2 h01 h02 h12 hx0 hx1 hx2
  | [a, b, c] =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx0 hx1 hx2 hx3
    have dropA : ∀ {x : α}, x ≠ a → x = a ∨ x = b ∨ x = c → x = b ∨ x = c := fun hne h => by
      rcases h with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr rfl
    have dropB : ∀ {x : α}, x ≠ b → x = a ∨ x = b ∨ x = c → x = a ∨ x = c := fun hne h => by
      rcases h with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr rfl
    have dropC : ∀ {x : α}, x ≠ c → x = a ∨ x = b ∨ x = c → x = a ∨ x = b := fun hne h => by
      rcases h with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hne
    rcases hx0 with rfl | rfl | rfl
    · exact pigeonhole2 h12 h13 h23 (dropA (Ne.symm h01) hx1) (dropA (Ne.symm h02) hx2) (dropA (Ne.symm h03) hx3)
    · exact pigeonhole2 h12 h13 h23 (dropB (Ne.symm h01) hx1) (dropB (Ne.symm h02) hx2) (dropB (Ne.symm h03) hx3)
    · exact pigeonhole2 h12 h13 h23 (dropC (Ne.symm h01) hx1) (dropC (Ne.symm h02) hx2) (dropC (Ne.symm h03) hx3)
  | _ :: _ :: _ :: _ :: _ => simp at hl

theorem det4_sum_rank1_lt4_zero {α : Type} (l : List α) (hl : l.length ≤ 3)
    (v0 v1 v2 v3 : α → Int) (w : α → Nat → Int) :
    det4
      (fun j => listSum l (fun x => v0 x * w x j))
      (fun j => listSum l (fun x => v1 x * w x j))
      (fun j => listSum l (fun x => v2 x * w x j))
      (fun j => listSum l (fun x => v3 x * w x j)) = 0 := by
  rw [det4_listSum0]
  apply listSum_eq_zero
  intro x0 hx0
  rw [det4_smul0, det4_listSum1, Int.mul_eq_zero]; right
  apply listSum_eq_zero
  intro x1 hx1
  rw [det4_smul1, det4_listSum2, Int.mul_eq_zero]; right
  apply listSum_eq_zero
  intro x2 hx2
  rw [det4_smul2, det4_listSum3, Int.mul_eq_zero]; right
  apply listSum_eq_zero
  intro x3 hx3
  rw [det4_smul3, Int.mul_eq_zero]; right
  rcases list_len_le3_pigeonhole l hl x0 x1 x2 x3 hx0 hx1 hx2 hx3 with
    h | h | h | h | h | h <;> subst h
  · exact det4_same01 _ _ _
  · exact det4_same02 _ _ _
  · exact det4_same03 _ _ _
  · exact det4_same12 _ _ _
  · exact det4_same13 _ _ _
  · exact det4_same23 _ _ _

theorem det4_mod2_row0 (a0 b0 r1 r2 r3 : Nat → Int)
    (h0 : ∀ j, j < 4 → a0 j % 2 = b0 j % 2) :
    det4 a0 r1 r2 r3 % 2 = det4 b0 r1 r2 r3 % 2 := by
  let d0 : Nat → Int := fun j => (a0 j - b0 j) / 2
  have hd0 : ∀ j, j < 4 → a0 j = b0 j + 2 * d0 j := by
    intro j hj
    have := h0 j hj
    dsimp only [d0]
    omega
  have hCong : det4 a0 r1 r2 r3 = det4 (fun j => b0 j + 2 * d0 j) r1 r2 r3 := by
    unfold det4 det2
    rw [hd0 0 (by omega), hd0 1 (by omega), hd0 2 (by omega), hd0 3 (by omega)]
  rw [hCong, det4_add0, det4_smul0]
  omega

theorem det4_mod2_row1 (r0 a1 b1 r2 r3 : Nat → Int)
    (h1 : ∀ j, j < 4 → a1 j % 2 = b1 j % 2) :
    det4 r0 a1 r2 r3 % 2 = det4 r0 b1 r2 r3 % 2 := by
  have hs1 := det4_swap01 r0 a1 r2 r3
  have hs2 := det4_swap01 r0 b1 r2 r3
  have h0 := det4_mod2_row0 a1 b1 r0 r2 r3 h1
  omega

theorem det4_mod2_row2 (r0 r1 a2 b2 r3 : Nat → Int)
    (h2 : ∀ j, j < 4 → a2 j % 2 = b2 j % 2) :
    det4 r0 r1 a2 r3 % 2 = det4 r0 r1 b2 r3 % 2 := by
  have hs1 := det4_swap12 r0 r1 a2 r3
  have hs2 := det4_swap12 r0 r1 b2 r3
  have h1 := det4_mod2_row1 r0 a2 b2 r1 r3 h2
  omega

theorem det4_mod2_row3 (r0 r1 r2 a3 b3 : Nat → Int)
    (h3 : ∀ j, j < 4 → a3 j % 2 = b3 j % 2) :
    det4 r0 r1 r2 a3 % 2 = det4 r0 r1 r2 b3 % 2 := by
  have hs1 := det4_swap23 r0 r1 r2 a3
  have hs2 := det4_swap23 r0 r1 r2 b3
  have h2 := det4_mod2_row2 r0 r1 a3 b3 r2 h3
  omega

theorem det4_mod2_congr (a0 a1 a2 a3 b0 b1 b2 b3 : Nat → Int)
    (h0 : ∀ j, j < 4 → a0 j % 2 = b0 j % 2)
    (h1 : ∀ j, j < 4 → a1 j % 2 = b1 j % 2)
    (h2 : ∀ j, j < 4 → a2 j % 2 = b2 j % 2)
    (h3 : ∀ j, j < 4 → a3 j % 2 = b3 j % 2) :
    det4 a0 a1 a2 a3 % 2 = det4 b0 b1 b2 b3 % 2 := by
  rw [det4_mod2_row0 a0 b0 a1 a2 a3 h0,
      det4_mod2_row1 b0 a1 b1 a2 a3 h1,
      det4_mod2_row2 b0 b1 a2 b2 a3 h2,
      det4_mod2_row3 b0 b1 b2 a3 b3 h3]

/-- Invertible 4x4 `F2` minor (`det4 % 2 = 1`) implies any mod-2 decomposition as a sum of
    rank-1 matrices `v_r ⊗ w_r` over `r in L` requires `L.length >= 4`. -/
theorem det4_mod2_one_implies_rank_ge_4 {α : Type} (l : List α)
    (M : Nat → Nat → Int) (v : α → Nat → Int) (w : α → Nat → Int)
    (hMatch : ∀ i j, i < 4 → j < 4 → M i j % 2 = listSum l (fun x => v x i * w x j) % 2)
    (hDet : det4 (M 0) (M 1) (M 2) (M 3) % 2 = 1) :
    l.length ≥ 4 := by
  apply Classical.byContradiction
  intro hLt
  have hLe : l.length ≤ 3 := by omega
  have hZ := det4_sum_rank1_lt4_zero l hLe (fun x => v x 0) (fun x => v x 1) (fun x => v x 2) (fun x => v x 3) w
  have hMod := det4_mod2_congr (M 0) (M 1) (M 2) (M 3)
    (fun j => listSum l (fun x => v x 0 * w x j))
    (fun j => listSum l (fun x => v x 1 * w x j))
    (fun j => listSum l (fun x => v x 2 * w x j))
    (fun j => listSum l (fun x => v x 3 * w x j))
    (fun j hj => hMatch 0 j (by omega) hj)
    (fun j hj => hMatch 1 j (by omega) hj)
    (fun j hj => hMatch 2 j (by omega) hj)
    (fun j hj => hMatch 3 j (by omega) hj)
  rw [hZ] at hMod
  omega

-- General Linear-Code Weight & Binary Griesmer Bound

def xorRange (k : Nat) (f : Nat → Bool) : Bool :=
  match k with
  | 0 => false
  | j + 1 => xor (xorRange j f) (f j)

def cw (G : Nat → Nat → Bool) (k m r : Nat) : Bool :=
  xorRange k (fun i => m.testBit i && G i r)

def griesmer2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, d => d + griesmer2 k ((d + 1) / 2)

theorem xorRange_xor (k : Nat) (f g : Nat → Bool) :
    xorRange k (fun i => xor (f i) (g i)) = xor (xorRange k f) (xorRange k g) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [xorRange, ih]
    cases xorRange j f <;> cases xorRange j g <;> cases f j <;> cases g j <;> rfl

theorem cw_xor (G : Nat → Nat → Bool) (k m1 m2 r : Nat) :
    cw G k (m1 ^^^ m2) r = xor (cw G k m1 r) (cw G k m2 r) := by
  unfold cw
  rw [← xorRange_xor]
  congr 1
  funext i
  rw [Nat.testBit_xor]
  cases m1.testBit i <;> cases m2.testBit i <;> cases G i r <;> rfl

theorem listCount_split {α : Type} (l : List α) (f : α → Bool) :
    listCount l f + (l.filter (fun x => !f x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listCount, List.filter_cons]
    by_cases h : f x
    · simp [h, List.length_cons]; omega
    · simp [h, List.length_cons]; omega

theorem listCount_filter_griesmer_identity {α : Type} (l : List α) (c0 c1 : α → Bool) :
    listCount l c0 + 2 * listCount (l.filter (fun x => !c0 x)) c1 =
    listCount l c1 + listCount l (fun x => xor (c0 x) (c1 x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listCount, List.filter_cons]
    by_cases hc0 : c0 x <;> by_cases hc1 : c1 x <;> simp [hc0, hc1, listCount] <;> omega

def argMinNZ : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, f =>
    if n == 0 then 1
    else
      let prev := argMinNZ n f
      if f (n + 1) < f prev then n + 1 else prev

theorem argMinNZ_spec (N : Nat) (hN : 1 ≤ N) (f : Nat → Nat) :
    1 ≤ argMinNZ N f ∧ argMinNZ N f ≤ N ∧ ∀ m, 1 ≤ m → m ≤ N → f (argMinNZ N f) ≤ f m := by
  induction N with
  | zero => omega
  | succ k ih =>
    simp only [argMinNZ]
    by_cases hk : k = 0
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨by omega, by omega, ?_⟩
      intro m hm1 hm2
      have : m = 1 := by omega
      subst this; exact Nat.le_refl _
    · have hk1 : 1 ≤ k := by omega
      have hkf : (k == 0) = false := beq_false_of_ne hk
      simp only [hkf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, hmin⟩ := ih hk1
      by_cases hlt : f (k + 1) < f (argMinNZ k f)
      · simp only [hlt, ↓reduceIte]
        refine ⟨by omega, by omega, ?_⟩
        intro m hm1 hm2
        by_cases hmk : m = k + 1
        · subst hmk; exact Nat.le_refl _
        · have := hmin m hm1 (by omega)
          omega
      · simp only [hlt, ↓reduceIte]
        refine ⟨h1, by omega, ?_⟩
        intro m hm1 hm2
        by_cases hmk : m = k + 1
        · subst hmk; omega
        · exact hmin m hm1 (by omega)

def findBit : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => if m % 2 == 1 then 0 else 1 + findBit k (m / 2)

theorem findBit_spec (k m : Nat) (hm1 : 1 ≤ m) (hm2 : m < 2 ^ k) :
    findBit k m < k ∧ m.testBit (findBit k m) = true := by
  induction k generalizing m with
  | zero => simp at hm2; omega
  | succ j ih =>
    simp only [findBit]
    by_cases hmod : m % 2 = 1
    · simp [Nat.testBit_zero, hmod]
    · have hb : (m % 2 == 1) = false := beq_false_of_ne hmod
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
      have hm_ge2 : 2 ≤ m := by omega
      obtain ⟨h1, h2⟩ := ih (m / 2) (by omega) (by omega)
      refine ⟨by omega, ?_⟩
      rw [Nat.add_comm 1 (findBit j (m / 2)), Nat.testBit_succ]
      exact h2

def insertZeroBit : Nat → Nat → Nat
  | 0, m' => 2 * m'
  | i0 + 1, m' => m' % 2 + 2 * insertZeroBit i0 (m' / 2)

theorem insertZeroBit_pos (i0 m' : Nat) (hm : 1 ≤ m') : 1 ≤ insertZeroBit i0 m' := by
  induction i0 generalizing m' with
  | zero => simp [insertZeroBit]; omega
  | succ j ih =>
    simp only [insertZeroBit]
    by_cases hmod : m' % 2 = 0
    · have := ih (m' / 2) (by omega)
      omega
    · omega

theorem insertZeroBit_lt (i0 k m' : Nat) (hi : i0 ≤ k) (hm : m' < 2 ^ k) :
    insertZeroBit i0 m' < 2 ^ (k + 1) := by
  induction i0 generalizing k m' with
  | zero =>
    simp only [insertZeroBit]
    rw [Nat.pow_succ, Nat.mul_comm]
    omega
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [insertZeroBit]
      have hpow1 : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpow2 : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have := ih k' (m' / 2) (by omega) (by omega)
      omega

theorem testBit_insertZeroBit_self (i0 m' : Nat) :
    (insertZeroBit i0 m').testBit i0 = false := by
  induction i0 generalizing m' with
  | zero => simp [insertZeroBit, Nat.testBit_zero]
  | succ j ih =>
    simp only [insertZeroBit, Nat.testBit_succ]
    have hdiv : (m' % 2 + 2 * insertZeroBit j (m' / 2)) / 2 = insertZeroBit j (m' / 2) := by omega
    rw [hdiv]
    exact ih (m' / 2)

theorem testBit_insertZeroBit_skip (i0 m' i : Nat) :
    (insertZeroBit i0 m').testBit (if i < i0 then i else i + 1) = m'.testBit i := by
  induction i0 generalizing m' i with
  | zero =>
    have hne : ¬ (i < 0) := by omega
    simp only [hne, ↓reduceIte, insertZeroBit]
    rw [Nat.testBit_succ]
    simp [Nat.mul_div_right _ (by omega : 0 < 2)]
  | succ j ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, insertZeroBit, Nat.testBit_zero]
      have hmod : (m' % 2 + 2 * insertZeroBit j (m' / 2)) % 2 = m' % 2 := by omega
      rw [hmod]
    | succ i' =>
      by_cases hlt : i' + 1 < j + 1
      · have hlt' : i' < j := by omega
        simp only [hlt, ↓reduceIte, insertZeroBit, Nat.testBit_succ]
        have hdiv : (m' % 2 + 2 * insertZeroBit j (m' / 2)) / 2 = insertZeroBit j (m' / 2) := by omega
        rw [hdiv]
        have := ih (m' / 2) i'
        simp only [hlt', ↓reduceIte] at this
        exact this
      · have hge' : ¬ (i' < j) := by omega
        simp only [hlt, ↓reduceIte, insertZeroBit]
        rw [Nat.testBit_succ, Nat.testBit_succ m' i']
        have hdiv : (m' % 2 + 2 * insertZeroBit j (m' / 2)) / 2 = insertZeroBit j (m' / 2) := by omega
        rw [hdiv]
        have := ih (m' / 2) i'
        simp only [hge', ↓reduceIte] at this
        exact this

theorem xorRange_insertZeroBit (k i0 m' : Nat) (hi : i0 ≤ k) (f : Nat → Bool) :
    xorRange k (fun i => m'.testBit i && f (if i < i0 then i else i + 1)) =
    xorRange (k + 1) (fun j => (insertZeroBit i0 m').testBit j && f j) := by
  induction k generalizing i0 m' with
  | zero =>
    have hi0 : i0 = 0 := by omega
    subst hi0
    simp [xorRange, insertZeroBit]
  | succ k' ih =>
    by_cases hlast : i0 = k' + 1
    · subst hlast
      simp only [xorRange]
      have htb : (insertZeroBit (k' + 1) m').testBit (k' + 1) = false := testBit_insertZeroBit_self (k' + 1) m'
      simp only [htb, Bool.false_and, Bool.xor_false]
      have heq : ∀ j, j ≤ k' →
          ((insertZeroBit (k' + 1) m').testBit j && f j) =
          (m'.testBit j && f (if j < k' + 1 then j else j + 1)) := by
        intro j hj
        have hlt : j < k' + 1 := by omega
        have hsk := testBit_insertZeroBit_skip (k' + 1) m' j
        simp only [hlt, ↓reduceIte] at hsk ⊢
        rw [hsk]
      suffices ∀ m, m ≤ k' + 1 →
          xorRange m (fun i => m'.testBit i && f (if i < k' + 1 then i else i + 1)) =
          xorRange m (fun j => (insertZeroBit (k' + 1) m').testBit j && f j) from
        this (k' + 1) (Nat.le_refl _)
      intro m hm
      induction m with
      | zero => rfl
      | succ p ihp =>
        simp only [xorRange]
        rw [ihp (by omega), heq p (by omega)]
    · have hik : i0 ≤ k' := by omega
      conv => lhs; unfold xorRange
      conv => rhs; unfold xorRange
      rw [ih i0 m' hik]
      have hge : ¬ (k' < i0) := by omega
      simp only [hge, ↓reduceIte]
      have hsk := testBit_insertZeroBit_skip i0 m' k'
      simp only [hge, ↓reduceIte] at hsk
      rw [hsk]

theorem binary_griesmer_list (k d : Nat) (G : Nat → Nat → Bool) (cols : List Nat)
    (hMin : ∀ m, 1 ≤ m → m < 2 ^ k → listCount cols (cw G k m) ≥ d) :
    cols.length ≥ griesmer2 k d := by
  induction k generalizing d G cols with
  | zero => simp [griesmer2]
  | succ k' ih =>
    have hpow_ge1 : 1 ≤ 2 ^ (k' + 1) - 1 := by
      have : 2 ^ (k' + 1) ≥ 2 := by
        have := Nat.pow_pos (by omega : 0 < 2) (n := k')
        rw [Nat.pow_succ, Nat.mul_comm]; omega
      omega
    let m0 := argMinNZ (2 ^ (k' + 1) - 1) (fun m => listCount cols (cw G (k' + 1) m))
    have hm0_spec := argMinNZ_spec (2 ^ (k' + 1) - 1) hpow_ge1 (fun m => listCount cols (cw G (k' + 1) m))
    have hm0_pos : 1 ≤ m0 := hm0_spec.1
    have hm0_lt : m0 < 2 ^ (k' + 1) := by have := hm0_spec.2.1; omega
    have hm0_min : ∀ m, 1 ≤ m → m < 2 ^ (k' + 1) →
        listCount cols (cw G (k' + 1) m0) ≤ listCount cols (cw G (k' + 1) m) := by
      intro m h1 h2; exact hm0_spec.2.2 m h1 (by omega)
    let w0 := listCount cols (cw G (k' + 1) m0)
    have hw0_ge_d : w0 ≥ d := hMin m0 hm0_pos hm0_lt
    let i0 := findBit (k' + 1) m0
    have hi0_lt : i0 < k' + 1 := (findBit_spec (k' + 1) m0 hm0_pos hm0_lt).1
    have hi0_bit : m0.testBit i0 = true := (findBit_spec (k' + 1) m0 hm0_pos hm0_lt).2
    let cols' := cols.filter (fun r => !(cw G (k' + 1) m0 r))
    let G' : Nat → Nat → Bool := fun i c => G (if i < i0 then i else i + 1) c
    have hSub : ∀ m', 1 ≤ m' → m' < 2 ^ k' → listCount cols' (cw G' k' m') ≥ (d + 1) / 2 := by
      intro m' hm'1 hm'2
      let m := insertZeroBit i0 m'
      have hm1 : 1 ≤ m := insertZeroBit_pos i0 m' hm'1
      have hm2 : m < 2 ^ (k' + 1) := insertZeroBit_lt i0 k' m' (by omega) hm'2
      have hm_bit : m.testBit i0 = false := testBit_insertZeroBit_self i0 m'
      have hm_ne : m ≠ m0 := by
        intro heq; rw [heq] at hm_bit; rw [hm_bit] at hi0_bit; exact Bool.false_ne_true hi0_bit
      have hmxor_pos : 1 ≤ m ^^^ m0 := by
        by_cases h0 : m ^^^ m0 = 0
        · exfalso
          exact hm_ne ((nat_xor_eq_zero_iff m m0).mp h0)
        · omega
      have hmxor_lt : m ^^^ m0 < 2 ^ (k' + 1) := nat_xor_lt_pow2 (k' + 1) m m0 hm2 hm0_lt
      have hMin1 : w0 ≤ listCount cols (cw G (k' + 1) m) := hm0_min m hm1 hm2
      have hMin2 : w0 ≤ listCount cols (cw G (k' + 1) (m ^^^ m0)) := hm0_min (m ^^^ m0) hmxor_pos hmxor_lt
      have hId := listCount_filter_griesmer_identity cols (cw G (k' + 1) m0) (cw G (k' + 1) m)
      have hXorEq : (fun x => xor (cw G (k' + 1) m0 x) (cw G (k' + 1) m x)) = cw G (k' + 1) (m ^^^ m0) := by
        funext r
        rw [cw_xor, Bool.xor_comm]
      rw [hXorEq] at hId
      have hCwEq : cw G' k' m' = cw G (k' + 1) m := by
        funext r
        unfold cw G'
        exact xorRange_insertZeroBit k' i0 m' (by omega) (fun j => G j r)
      rw [hCwEq]
      change w0 + 2 * listCount cols' (cw G (k' + 1) m) = _ at hId
      omega
    have hIH := ih ((d + 1) / 2) G' cols' hSub
    have hSplit := listCount_split cols (cw G (k' + 1) m0)
    change w0 + cols'.length = cols.length at hSplit
    simp only [griesmer2]
    omega

/-- General `F2` Griesmer Theorem: any `[n, k, d]` binary linear code satisfies
    `n >= sum_{i=0}^{k-1} ceil(d / 2^i)`. -/
theorem binary_griesmer_bound (k n d : Nat) (G : Nat → Nat → Bool)
    (hMin : ∀ m, 1 ≤ m → m < 2 ^ k → listCount (List.range n) (cw G k m) ≥ d) :
    n ≥ griesmer2 k d := by
  have h := binary_griesmer_list k d G (List.range n) hMin
  rw [List.length_range] at h
  exact h

theorem griesmer2_8_4 : griesmer2 8 4 = 12 := by rfl

-- Connecting invertible 4x4 F2 minor of a slice combination to codeword Hamming weight >= 4

def sliceComb (D : Nat) (T : Nat → Nat → Nat → Int) (m j k : Nat) : Int :=
  sumRange D (fun i => bitInt m i * T i j k)

theorem cw_iff_sum_mod2 (G : Nat → Nat → Bool) (k m r : Nat) :
    (cw G k m r = true ↔ (sumRange k (fun i => if m.testBit i && G i r then 1 else 0)) % 2 = 1) := by
  unfold cw
  induction k with
  | zero => simp [xorRange, sumRange]
  | succ j ih =>
    simp only [xorRange, sumRange]
    cases hj : (m.testBit j && G j r)
    · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      exact ih
    · simp only [Bool.xor_true, ↓reduceIte]
      constructor
      · intro h
        cases hxr : xorRange j (fun i => m.testBit i && G i r)
        · have hz : (sumRange j fun i => if m.testBit i && G i r then (1 : Int) else 0) % 2 ≠ 1 := by
            intro hc; have := ih.mpr hc; rw [this] at hxr; exact Bool.noConfusion hxr
          omega
        · rw [hxr] at h; exact absurd h (by decide)
      · intro h
        have hEven : (sumRange j fun i => if m.testBit i && G i r then (1 : Int) else 0) % 2 = 0 := by omega
        have hF : xorRange j (fun i => m.testBit i && G i r) = false := by
          cases hxr : xorRange j (fun i => m.testBit i && G i r)
          · rfl
          · have := ih.mp hxr; omega
        rw [hF]; rfl

/-- General Minor-to-Codeword Weight Lemma:
    If `(U, V, W)` is any rank-`R` `F2` decomposition of a `D x D2 x D3` tensor `T`,
    and the slice combination `S_m` (`m in 1..2^D-1`) has a 4x4 minor `(R_idx, C_idx)` with
    `det4 % 2 = 1`, then the mode-1 codeword `cw (U % 2) D m` has Hamming weight `>= 4`. -/
theorem invertible_4x4_minor_implies_codeword_weight_ge_4
    (D D2 D3 R : Nat) (T : Nat → Nat → Nat → Int) (U V W : Nat → Nat → Int)
    (hDecomp : ∀ a b c, a < D → b < D2 → c < D3 → evalRank1 U V W R a b c % 2 = T a b c % 2)
    (m : Nat) (R_idx C_idx : Nat → Nat)
    (hR : ∀ u, u < 4 → R_idx u < D2) (hC : ∀ v, v < 4 → C_idx v < D3)
    (hDet : det4
      (fun v => sliceComb D T m (R_idx 0) (C_idx v))
      (fun v => sliceComb D T m (R_idx 1) (C_idx v))
      (fun v => sliceComb D T m (R_idx 2) (C_idx v))
      (fun v => sliceComb D T m (R_idx 3) (C_idx v)) % 2 = 1) :
    let G : Nat → Nat → Bool := fun a r => (U r a % 2) == 1
    listCount (List.range R) (cw G D m) ≥ 4 := by
  intro G
  let p : Nat → Bool := cw G D m
  let act := (List.range R).filter p
  have hCountLen : listCount (List.range R) p = act.length := by
    have hGen : ∀ (xs : List Nat), listCount xs p = (xs.filter p).length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x rest ih =>
        simp only [listCount, List.filter_cons]
        by_cases hx : p x = true
        · simp [hx, ih]; omega
        · have hxf : p x = false := Bool.eq_false_iff.mpr hx
          simp [hxf, ih]
    exact hGen (List.range R)
  rw [hCountLen]
  apply det4_mod2_one_implies_rank_ge_4 act
    (fun u v => sliceComb D T m (R_idx u) (C_idx v))
    (fun r u => V r (R_idx u)) (fun r v => W r (C_idx v))
  · intro u v hu hv
    unfold sliceComb
    have hb := hR u hu
    have hc := hC v hv
    have hCong : sumRange D (fun a => bitInt m a * T a (R_idx u) (C_idx v)) % 2 =
        sumRange D (fun a => bitInt m a * evalRank1 U V W R a (R_idx u) (C_idx v)) % 2 := by
      apply sumRange_mod2_congr; intro a ha
      exact mul_mod2_congr _ _ _ _ rfl (hDecomp a (R_idx u) (C_idx v) ha hb hc).symm
    rw [hCong]
    unfold evalRank1
    have hSwap : sumRange D (fun a => bitInt m a * sumRange R (fun r => U r a * V r (R_idx u) * W r (C_idx v))) =
        sumRange R (fun r => (sumRange D (fun a => bitInt m a * U r a)) * (V r (R_idx u) * W r (C_idx v))) := by
      rw [sumRange_congr D _ (fun a => sumRange R (fun r => (bitInt m a * U r a) * (V r (R_idx u) * W r (C_idx v)))) (fun a _ => by
        rw [← sumRange_mul_left]
        apply sumRange_congr; intro r _; simp only [Int.mul_assoc])]
      rw [sumRange_comm]
      apply sumRange_congr; intro r _
      rw [sumRange_mul_right]
    rw [hSwap]
    have hModBit : ∀ r, (sumRange D (fun a => bitInt m a * U r a)) % 2 =
        if p r then 1 else 0 := by
      intro r
      have hModEq : sumRange D (fun a => bitInt m a * U r a) % 2 =
          sumRange D (fun a => if m.testBit a && G a r then 1 else 0) % 2 := by
        apply sumRange_mod2_congr; intro a _
        unfold bitInt G
        by_cases hma : m.testBit a = true <;> by_cases hua : U r a % 2 = 1
        · simp [hma, hua]
        · have hub : (U r a % 2 == 1) = false := beq_false_of_ne hua
          have eu : U r a = 2 * (U r a / 2) := by omega
          simp [hma, hub]; rw [eu]; omega
        · have hmaf : m.testBit a = false := Bool.eq_false_iff.mpr hma
          simp [hmaf]
        · have hmaf : m.testBit a = false := Bool.eq_false_iff.mpr hma
          simp [hmaf]
      rw [hModEq]
      cases hpr : p r
      · have : sumRange D (fun a => if m.testBit a && G a r then (1 : Int) else 0) % 2 ≠ 1 := by
          intro h1
          have := (cw_iff_sum_mod2 G D m r).mpr h1
          change p r = true at this
          rw [hpr] at this; exact Bool.noConfusion this
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · exact (cw_iff_sum_mod2 G D m r).mp hpr
    have hRed : sumRange R (fun r => sumRange D (fun a => bitInt m a * U r a) * (V r (R_idx u) * W r (C_idx v))) % 2 =
        sumRange R (fun r => if p r then V r (R_idx u) * W r (C_idx v) else 0) % 2 := by
      apply sumRange_mod2_congr; intro r _
      cases hpr : p r
      · have hm : sumRange D (fun a => bitInt m a * U r a) % 2 = (0 : Int) % 2 := by simpa [hpr] using hModBit r
        rw [mul_mod2_congr _ _ _ _ hm rfl]
        simp
      · have hm : sumRange D (fun a => bitInt m a * U r a) % 2 = (1 : Int) % 2 := by simpa [hpr] using hModBit r
        rw [mul_mod2_congr _ _ _ _ hm rfl]
        simp
    rw [hRed, sumRange_filter_split R p (fun r => V r (R_idx u) * W r (C_idx v))]
  · exact hDet

-- Concrete T_8 (8x8x8) projection, all-255-slices rank >= 4 certification, and Griesmer bound >= 12

def PA8 : Nat → Nat → Int := matLookup PA8Mat
def PB8 : Nat → Nat → Int := matLookup PB8Mat
def PC8 : Nat → Nat → Int := matLookup PC8Mat

def T_8 (i j k : Nat) : Int := ((T8Data.getD i []).getD j []).getD k 0

def sparseListAux (idx : Nat) : List Int → List (Nat × Int)
  | [] => []
  | x :: xs => if x == 0 then sparseListAux (idx + 1) xs else (idx, x) :: sparseListAux (idx + 1) xs

def sparseRow (M : List (List Int)) (i : Nat) : List (Nat × Int) :=
  sparseListAux 0 (M.getD i [])

theorem sumRange_sparseListAux (idx : Nat) (xs : List Int) (f : Nat → Int) :
    sumRange xs.length (fun a => xs.getD a 0 * f (idx + a)) =
    listSum (sparseListAux idx xs) (fun p => p.2 * f p.1) := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, sparseListAux]
    have hShift : ∀ n (g : Nat → Int), sumRange (n + 1) g = g 0 + sumRange n (fun a => g (a + 1)) := by
      intro n g
      induction n with
      | zero => simp [sumRange]
      | succ k ihk => simp only [sumRange] at ihk ⊢; rw [ihk]; omega
    rw [hShift]
    simp only [List.getD_cons_zero, Nat.add_zero]
    have ih' := ih (idx + 1)
    have hRestEq : sumRange rest.length (fun a => (x :: rest).getD (a + 1) 0 * f (idx + (a + 1))) =
        sumRange rest.length (fun a => rest.getD a 0 * f (idx + 1 + a)) := by
      apply sumRange_congr; intro a _
      simp only [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 a]
    rw [hRestEq, ih']
    by_cases hx : x = 0
    · subst hx; simp
    · have hxf : (x == 0) = false := beq_false_of_ne hx
      simp [hxf, listSum]

theorem sumRange16_sparseRow (M : List (List Int)) (hRows : M.all (fun r => r.length == 16) = true)
    (i : Nat) (hi : i < M.length) (f : Nat → Int) :
    sumRange 16 (fun a => matLookup M i a * f a) =
    listSum (sparseRow M i) (fun p => p.2 * f p.1) := by
  have hAll : ∀ r ∈ M, r.length = 16 := by
    rw [List.all_eq_true] at hRows
    intro r hr; exact beq_iff_eq.mp (hRows r hr)
  have hMem : M.getD i [] ∈ M := by
    have hGet : M.getD i [] = M[i] := by
      unfold List.getD
      simp [List.getElem?_eq_getElem hi]
    rw [hGet]
    exact List.getElem_mem hi
  have hLen : (M.getD i []).length = 16 := hAll _ hMem
  unfold sparseRow matLookup
  rw [← hLen]
  have hEq := sumRange_sparseListAux 0 (M.getD i []) f
  simp only [Nat.zero_add] at hEq
  exact hEq

theorem PA8_len : PA8Mat.length = 8 := by rfl
theorem PB8_len : PB8Mat.length = 8 := by rfl
theorem PC8_len : PC8Mat.length = 8 := by rfl
theorem PA8_cols : PA8Mat.all (fun r => r.length == 16) = true := by rfl
theorem PB8_cols : PB8Mat.all (fun r => r.length == 16) = true := by rfl
theorem PC8_cols : PC8Mat.all (fun r => r.length == 16) = true := by rfl

def projTres16Sparse (i j k : Nat) : Int :=
  listSum (sparseRow PA8Mat i) (fun (a, pa) => pa *
    listSum (sparseRow PB8Mat j) (fun (b, pb) => pb *
      listSum (sparseRow PC8Mat k) (fun (c, pc) => pc * T_res16 a b c)))

theorem projTres16_kernel :
    allN 8 (fun i => allN 8 (fun j => allN 8 (fun k =>
      projTres16Sparse i j k == T_8 i j k))) = true := by rfl

/-- Exact 8x8x8 Tucker projection `(PA8, PB8, PC8) · T_res16` equals `T_8` from `res16_analysis.json`. -/
theorem proj_Tres16_eq_T8 :
    ∀ i j k, i < 8 → j < 8 → k < 8 →
      tuckerProj 16 16 16 PA8 PB8 PC8 T_res16 i j k = T_8 i j k := by
  intro i j k hi hj hk
  rw [tuckerProj_eq_separable]
  have h1 : sumRange 16 (fun a => PA8 i a * sumRange 16 (fun b => PB8 j b * sumRange 16 (fun c => PC8 k c * T_res16 a b c))) =
      projTres16Sparse i j k := by
    unfold projTres16Sparse
    rw [show PA8 = matLookup PA8Mat from rfl, sumRange16_sparseRow PA8Mat PA8_cols i (by rw [PA8_len]; exact hi)]
    apply listSum_congr; intro ⟨a, pa⟩ _
    congr 1
    rw [show PB8 = matLookup PB8Mat from rfl, sumRange16_sparseRow PB8Mat PB8_cols j (by rw [PB8_len]; exact hj)]
    apply listSum_congr; intro ⟨b, pb⟩ _
    congr 1
    rw [show PC8 = matLookup PC8Mat from rfl, sumRange16_sparseRow PC8Mat PC8_cols k (by rw [PC8_len]; exact hk)]
  rw [h1]
  have hKer := allN_sound 8 _ (allN_sound 8 _ (allN_sound 8 _ projTres16_kernel i hi) j hj) k hk
  exact beq_iff_eq.mp hKer

def T8Mod2Entry (i j k : Nat) : Nat :=
  (((T8Mod2Slices.getD i []).getD j 0) >>> k) &&& 1

theorem T8Mod2Slices_match_kernel :
    allN 8 (fun i => allN 8 (fun j => allN 8 (fun k =>
      (T8Mod2Entry i j k : Int) == T_8 i j k % 2))) = true := by rfl

def sliceMask8Row (m j : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | i + 1, acc =>
      if m.testBit i then go i (acc ^^^ ((T8Mod2Slices.getD i []).getD j 0))
      else go i acc
  go 8 0

def det4Bool (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : Nat) : Bool :=
  let d01 := (a00 * a11 ^^^ a01 * a10) &&& 1
  let d23 := (a22 * a33 ^^^ a23 * a32) &&& 1
  let e02 := (a00 * a12 ^^^ a02 * a10) &&& 1
  let e13 := (a21 * a33 ^^^ a23 * a31) &&& 1
  let f03 := (a00 * a13 ^^^ a03 * a10) &&& 1
  let f12 := (a21 * a32 ^^^ a22 * a31) &&& 1
  let g12 := (a01 * a12 ^^^ a02 * a11) &&& 1
  let g03 := (a20 * a33 ^^^ a23 * a30) &&& 1
  let h13 := (a01 * a13 ^^^ a03 * a11) &&& 1
  let h02 := (a20 * a32 ^^^ a22 * a30) &&& 1
  let k23 := (a02 * a13 ^^^ a03 * a12) &&& 1
  let k01 := (a20 * a31 ^^^ a21 * a30) &&& 1
  let s := (d01 * d23) ^^^ (e02 * e13) ^^^ (f03 * f12) ^^^ (g12 * g03) ^^^ (h13 * h02) ^^^ (k23 * k01)
  (s &&& 1) == 1

def getT8Minor (m : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  ((T8Minors.getD ((m - 1) / 16) []).getD ((m - 1) % 16) (0, 0, 0, 0, 0, 0, 0, 0))

def checkT8Minor (m : Nat) : Bool :=
  let (r0, r1, r2, r3, c0, c1, c2, c3) := getT8Minor m
  (r0 < 8 && r1 < 8 && r2 < 8 && r3 < 8 && c0 < 8 && c1 < 8 && c2 < 8 && c3 < 8) &&
  let row0 := sliceMask8Row m r0
  let row1 := sliceMask8Row m r1
  let row2 := sliceMask8Row m r2
  let row3 := sliceMask8Row m r3
  let bit (row c : Nat) : Nat := (row >>> c) &&& 1
  det4Bool
    (bit row0 c0) (bit row0 c1) (bit row0 c2) (bit row0 c3)
    (bit row1 c0) (bit row1 c1) (bit row1 c2) (bit row1 c3)
    (bit row2 c0) (bit row2 c1) (bit row2 c2) (bit row2 c3)
    (bit row3 c0) (bit row3 c1) (bit row3 c2) (bit row3 c3)

def all255 (p : Nat → Bool) : Bool :=
  all16 (fun hi => all16 (fun lo =>
    let m0 := 16 * hi + lo
    if m0 < 255 then p m0 else true))

theorem all255_sound (p : Nat → Bool) (h : all255 p = true) :
    ∀ m0, m0 < 255 → p m0 = true := by
  intro m0 hm0
  have hhi := all16_sound _ h (m0 / 16) (by omega)
  have hlo := all16_sound _ hhi (m0 % 16) (by omega)
  have hmEq : 16 * (m0 / 16) + m0 % 16 = m0 := by omega
  dsimp only at hlo
  rw [hmEq] at hlo
  simp only [hm0, ↓reduceIte] at hlo
  exact hlo

theorem T8All255Minors_kernel :
    all255 (fun m0 => checkT8Minor (m0 + 1)) = true := by rfl

theorem and_1_eq_mod2 (x : Nat) : x &&& 1 = x % 2 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and]
  cases t with
  | zero => simp [Nat.testBit_zero]
  | succ t' =>
    rw [Nat.testBit_succ 1 t']; simp [Nat.zero_testBit]
    have hlt : x % 2 < 2 ^ (t' + 1) :=
      Nat.lt_of_lt_of_le (Nat.mod_lt x (by omega))
        (by simpa [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ t' + 1))
    exact testBit_lt_pow2_false (x % 2) (t' + 1) hlt

theorem bit_xor_and1_mod2 (x y : Nat) :
    (((x ^^^ y) &&& 1 : Nat) : Int) = (((x &&& 1 : Nat) : Int) + ((y &&& 1 : Nat) : Int)) % 2 := by
  rw [and_1_eq_mod2, and_1_eq_mod2, and_1_eq_mod2]
  have hx0 : x.testBit 0 = decide (x % 2 = 1) := Nat.testBit_zero x
  have hy0 : y.testBit 0 = decide (y % 2 = 1) := Nat.testBit_zero y
  have hxy0 : (x ^^^ y).testBit 0 = decide ((x ^^^ y) % 2 = 1) := Nat.testBit_zero (x ^^^ y)
  rw [Nat.testBit_xor, hx0, hy0] at hxy0
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have hxy : (x ^^^ y) % 2 = 0 ∨ (x ^^^ y) % 2 = 1 := by omega
  rcases hx with hx' | hx' <;> rcases hy with hy' | hy' <;> rcases hxy with hxy' | hxy' <;>
    · rw [hx', hy', hxy'] at hxy0 ⊢
      first | rfl | exact absurd hxy0 (by decide)

theorem sliceMask8Row_mod2 (m j k : Nat) (hj : j < 8) (hk : k < 8) :
    (((sliceMask8Row m j >>> k) &&& 1 : Nat) : Int) = sliceComb 8 T_8 m j k % 2 := by
  have hMod : ∀ n, n ≤ 8 → ∀ acc : Nat,
      ((((sliceMask8Row.go m j n acc) >>> k) &&& 1 : Nat) : Int) =
      ((((acc >>> k) &&& 1 : Nat) : Int) +
      sumRange n (fun i => bitInt m i * T_8 i j k)) % 2 := by
    intro n
    induction n with
    | zero =>
      intro _ acc
      simp only [sliceMask8Row.go, sumRange, Int.add_zero]
      have hlt : (acc >>> k) &&& 1 < 2 := by have := Nat.and_le_right (n := acc >>> k) (m := 1); omega
      omega
    | succ i ih =>
      intro hi8 acc
      simp only [sliceMask8Row.go, sumRange]
      have hi : i < 8 := by omega
      have hEntry := allN_sound 8 _ (allN_sound 8 _ (allN_sound 8 _ T8Mod2Slices_match_kernel i hi) j hj) k hk
      simp only [beq_iff_eq] at hEntry
      unfold T8Mod2Entry at hEntry
      by_cases hm : m.testBit i = true
      · simp only [hm, ↓reduceIte]
        rw [ih (by omega)]
        have hXor : (((acc ^^^ (T8Mod2Slices.getD i []).getD j 0) >>> k) &&& 1 : Nat) =
            (((acc >>> k) ^^^ ((T8Mod2Slices.getD i []).getD j 0 >>> k)) &&& 1) := by
          apply Nat.eq_of_testBit_eq; intro t
          simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor]
        rw [hXor, bit_xor_and1_mod2, hEntry]
        have hBit1 : bitInt m i = 1 := by unfold bitInt; simp [hm]
        rw [hBit1, Int.one_mul]
        have eT : T_8 i j k = 2 * (T_8 i j k / 2) + T_8 i j k % 2 := by omega
        omega
      · have hmf : m.testBit i = false := Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ↓reduceIte]
        rw [ih (by omega)]
        have hBit0 : bitInt m i = 0 := by unfold bitInt; simp [hmf]
        rw [hBit0, Int.zero_mul, Int.add_zero]
  have hRes := hMod 8 (Nat.le_refl 8) 0
  have h0 : ((0 >>> k) &&& 1 : Nat) = 0 := by simp [Nat.zero_shiftRight]
  rw [h0] at hRes
  simpa [sliceMask8Row, sliceComb] using hRes

theorem sum6_mod2_eq (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Int)
    (h0 : a0 % 2 = b0 % 2) (h1 : a1 % 2 = b1 % 2) (h2 : a2 % 2 = b2 % 2)
    (h3 : a3 % 2 = b3 % 2) (h4 : a4 % 2 = b4 % 2) (h5 : a5 % 2 = b5 % 2) :
    (a0 - a1 + a2 + a3 - a4 + a5) % 2 = (b0 + b1 + b2 + b3 + b4 + b5) % 2 := by
  omega

theorem det4Bool_sound (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : Nat)
    (hBool : det4Bool a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 = true)
    (r0 r1 r2 r3 : Nat → Int)
    (hr0 : r0 0 % 2 = a00 % 2 ∧ r0 1 % 2 = a01 % 2 ∧ r0 2 % 2 = a02 % 2 ∧ r0 3 % 2 = a03 % 2)
    (hr1 : r1 0 % 2 = a10 % 2 ∧ r1 1 % 2 = a11 % 2 ∧ r1 2 % 2 = a12 % 2 ∧ r1 3 % 2 = a13 % 2)
    (hr2 : r2 0 % 2 = a20 % 2 ∧ r2 1 % 2 = a21 % 2 ∧ r2 2 % 2 = a22 % 2 ∧ r2 3 % 2 = a23 % 2)
    (hr3 : r3 0 % 2 = a30 % 2 ∧ r3 1 % 2 = a31 % 2 ∧ r3 2 % 2 = a32 % 2 ∧ r3 3 % 2 = a33 % 2) :
    det4 r0 r1 r2 r3 % 2 = 1 := by
  have hCong := det4_mod2_congr r0 r1 r2 r3
    (fun j => ([a00, a01, a02, a03].getD j 0 : Int))
    (fun j => ([a10, a11, a12, a13].getD j 0 : Int))
    (fun j => ([a20, a21, a22, a23].getD j 0 : Int))
    (fun j => ([a30, a31, a32, a33].getD j 0 : Int))
    (fun j hj => by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> first | exact hr0.1 | exact hr0.2.1 | exact hr0.2.2.1 | exact hr0.2.2.2)
    (fun j hj => by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> first | exact hr1.1 | exact hr1.2.1 | exact hr1.2.2.1 | exact hr1.2.2.2)
    (fun j hj => by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> first | exact hr2.1 | exact hr2.2.1 | exact hr2.2.2.1 | exact hr2.2.2.2)
    (fun j hj => by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> first | exact hr3.1 | exact hr3.2.1 | exact hr3.2.2.1 | exact hr3.2.2.2)
  rw [hCong]
  clear hCong
  unfold det4Bool at hBool
  simp only [beq_iff_eq] at hBool
  unfold det4 det2
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hAnd1 : ∀ x : Nat, ((x &&& 1 : Nat) : Int) = (x : Int) % 2 := by
    intro x; rw [and_1_eq_mod2, Int.natCast_emod]; rfl
  have hD2 : ∀ x0 x1 y0 y1 : Nat,
      ((((x0 * y1 ^^^ x1 * y0) &&& 1 : Nat) : Int)) = ((x0 : Int) * (y1 : Int) - (x1 : Int) * (y0 : Int)) % 2 := by
    intro x0 x1 y0 y1
    rw [bit_xor_and1_mod2, hAnd1, hAnd1]
    simp only [Int.natCast_mul]
    omega
  have hModPair : ∀ A B : Int, ((A % 2) * (B % 2)) % 2 = (A * B) % 2 :=
    fun A B => (mul_mod2_eq A B).symm
  have hAll : ∀ p0 p1 p2 p3 p4 p5 : Nat,
      (((p0 ^^^ p1 ^^^ p2 ^^^ p3 ^^^ p4 ^^^ p5) &&& 1 : Nat) : Int) =
      ((p0 &&& 1 : Nat) + (p1 &&& 1 : Nat) + (p2 &&& 1 : Nat) +
       (p3 &&& 1 : Nat) + (p4 &&& 1 : Nat) + (p5 &&& 1 : Nat) : Int) % 2 := by
    intro p0 p1 p2 p3 p4 p5
    rw [bit_xor_and1_mod2, bit_xor_and1_mod2, bit_xor_and1_mod2, bit_xor_and1_mod2, bit_xor_and1_mod2]
    omega
  have hBoolInt : ((((
      (((a00 * a11 ^^^ a01 * a10) &&& 1) * ((a22 * a33 ^^^ a23 * a32) &&& 1)) ^^^
      (((a00 * a12 ^^^ a02 * a10) &&& 1) * ((a21 * a33 ^^^ a23 * a31) &&& 1)) ^^^
      (((a00 * a13 ^^^ a03 * a10) &&& 1) * ((a21 * a32 ^^^ a22 * a31) &&& 1)) ^^^
      (((a01 * a12 ^^^ a02 * a11) &&& 1) * ((a20 * a33 ^^^ a23 * a30) &&& 1)) ^^^
      (((a01 * a13 ^^^ a03 * a11) &&& 1) * ((a20 * a32 ^^^ a22 * a30) &&& 1)) ^^^
      (((a02 * a13 ^^^ a03 * a12) &&& 1) * ((a20 * a31 ^^^ a21 * a30) &&& 1))) &&& 1 : Nat) : Int)) = 1 := by
    rw [hBool]; rfl
  rw [hAll] at hBoolInt
  have hTerm : ∀ x y : Nat, (((x &&& 1) * (y &&& 1)) &&& 1 : Nat) = (x &&& 1) * (y &&& 1) := by
    intro x y
    have hx : x &&& 1 < 2 := by have := Nat.and_le_right (n := x) (m := 1); omega
    have hy : y &&& 1 < 2 := by have := Nat.and_le_right (n := y) (m := 1); omega
    rcases (by omega : x &&& 1 = 0 ∨ x &&& 1 = 1) with h1 | h1 <;>
    rcases (by omega : y &&& 1 = 0 ∨ y &&& 1 = 1) with h2 | h2 <;>
    simp [h1, h2]
  rw [hTerm, hTerm, hTerm, hTerm, hTerm, hTerm] at hBoolInt
  have hP0 : ((((a00 * a11 ^^^ a01 * a10) &&& 1) * ((a22 * a33 ^^^ a23 * a32) &&& 1) : Nat) : Int) % 2 =
      (((a00 : Int) * a11 - a01 * a10) * (a22 * a33 - a23 * a32)) % 2 := by
    change (((((a00 * a11 ^^^ a01 * a10) &&& 1 : Nat) : Int) *
             (((a22 * a33 ^^^ a23 * a32) &&& 1 : Nat) : Int))) % 2 = _
    rw [hD2, hD2, hModPair]
  have hP1 : ((((a00 * a12 ^^^ a02 * a10) &&& 1) * ((a21 * a33 ^^^ a23 * a31) &&& 1) : Nat) : Int) % 2 =
      (((a00 : Int) * a12 - a02 * a10) * (a21 * a33 - a23 * a31)) % 2 := by
    change (((((a00 * a12 ^^^ a02 * a10) &&& 1 : Nat) : Int) *
             (((a21 * a33 ^^^ a23 * a31) &&& 1 : Nat) : Int))) % 2 = _
    rw [hD2, hD2, hModPair]
  have hP2 : ((((a00 * a13 ^^^ a03 * a10) &&& 1) * ((a21 * a32 ^^^ a22 * a31) &&& 1) : Nat) : Int) % 2 =
      (((a00 : Int) * a13 - a03 * a10) * (a21 * a32 - a22 * a31)) % 2 := by
    change (((((a00 * a13 ^^^ a03 * a10) &&& 1 : Nat) : Int) *
             (((a21 * a32 ^^^ a22 * a31) &&& 1 : Nat) : Int))) % 2 = _
    rw [hD2, hD2, hModPair]
  have hP3 : ((((a01 * a12 ^^^ a02 * a11) &&& 1) * ((a20 * a33 ^^^ a23 * a30) &&& 1) : Nat) : Int) % 2 =
      (((a01 : Int) * a12 - a02 * a11) * (a20 * a33 - a23 * a30)) % 2 := by
    change (((((a01 * a12 ^^^ a02 * a11) &&& 1 : Nat) : Int) *
             (((a20 * a33 ^^^ a23 * a30) &&& 1 : Nat) : Int))) % 2 = _
    rw [hD2, hD2, hModPair]
  have hP4 : ((((a01 * a13 ^^^ a03 * a11) &&& 1) * ((a20 * a32 ^^^ a22 * a30) &&& 1) : Nat) : Int) % 2 =
      (((a01 : Int) * a13 - a03 * a11) * (a20 * a32 - a22 * a30)) % 2 := by
    change (((((a01 * a13 ^^^ a03 * a11) &&& 1 : Nat) : Int) *
             (((a20 * a32 ^^^ a22 * a30) &&& 1 : Nat) : Int))) % 2 = _
    rw [hD2, hD2, hModPair]
  have hP5 : ((((a02 * a13 ^^^ a03 * a12) &&& 1) * ((a20 * a31 ^^^ a21 * a30) &&& 1) : Nat) : Int) % 2 =
      (((a02 : Int) * a13 - a03 * a12) * (a20 * a31 - a21 * a30)) % 2 := by
    change (((((a02 * a13 ^^^ a03 * a12) &&& 1 : Nat) : Int) *
             (((a20 * a31 ^^^ a21 * a30) &&& 1 : Nat) : Int))) % 2 = _
    rw [hD2, hD2, hModPair]
  rw [sum6_mod2_eq _ _ _ _ _ _ _ _ _ _ _ _ hP0.symm hP1.symm hP2.symm hP3.symm hP4.symm hP5.symm]
  exact hBoolInt

theorem sliceMask8Row_mod2_eq_mod2 (m j k : Nat) (hj : j < 8) (hk : k < 8) :
    sliceComb 8 T_8 m j k % 2 = (((sliceMask8Row m j >>> k) &&& 1 : Nat) : Int) % 2 := by
  have h1 := (sliceMask8Row_mod2 m j k hj hk).symm
  have hlt : (sliceMask8Row m j >>> k) &&& 1 < 2 := by
    have := Nat.and_le_right (n := sliceMask8Row m j >>> k) (m := 1); omega
  rw [h1]
  omega

/-- For every nonzero slice mask `m in 1..255` of `T_8`, the explicit 4x4 minor in `T8Minors`
    has all indices `< 8` and `det4 % 2 = 1` (kernel-certified `by rfl`). -/
theorem T8_all_255_slices_det4_one :
    ∀ m, 1 ≤ m → m < 256 →
      let (r0, r1, r2, r3, c0, c1, c2, c3) := getT8Minor m
      r0 < 8 ∧ r1 < 8 ∧ r2 < 8 ∧ r3 < 8 ∧ c0 < 8 ∧ c1 < 8 ∧ c2 < 8 ∧ c3 < 8 ∧
      det4
        (fun v => sliceComb 8 T_8 m ([r0, r1, r2, r3].getD 0 0) ([c0, c1, c2, c3].getD v 0))
        (fun v => sliceComb 8 T_8 m ([r0, r1, r2, r3].getD 1 0) ([c0, c1, c2, c3].getD v 0))
        (fun v => sliceComb 8 T_8 m ([r0, r1, r2, r3].getD 2 0) ([c0, c1, c2, c3].getD v 0))
        (fun v => sliceComb 8 T_8 m ([r0, r1, r2, r3].getD 3 0) ([c0, c1, c2, c3].getD v 0)) % 2 = 1 := by
  intro m hm1 hm2
  have hKer := all255_sound _ T8All255Minors_kernel (m - 1) (by omega)
  have hmEq : m - 1 + 1 = m := by omega
  rw [hmEq] at hKer
  dsimp only [checkT8Minor] at hKer
  rcases hTup : getT8Minor m with ⟨r0, r1, r2, r3, c0, c1, c2, c3⟩
  rw [hTup] at hKer
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hKer
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hDetB⟩ := hKer
  refine ⟨hr0, hr1, hr2, hr3, hc0, hc1, hc2, hc3, ?_⟩
  apply det4Bool_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hDetB
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · exact sliceMask8Row_mod2_eq_mod2 m r0 c0 hr0 hc0
    · exact sliceMask8Row_mod2_eq_mod2 m r0 c1 hr0 hc1
    · exact sliceMask8Row_mod2_eq_mod2 m r0 c2 hr0 hc2
    · exact sliceMask8Row_mod2_eq_mod2 m r0 c3 hr0 hc3
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · exact sliceMask8Row_mod2_eq_mod2 m r1 c0 hr1 hc0
    · exact sliceMask8Row_mod2_eq_mod2 m r1 c1 hr1 hc1
    · exact sliceMask8Row_mod2_eq_mod2 m r1 c2 hr1 hc2
    · exact sliceMask8Row_mod2_eq_mod2 m r1 c3 hr1 hc3
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · exact sliceMask8Row_mod2_eq_mod2 m r2 c0 hr2 hc0
    · exact sliceMask8Row_mod2_eq_mod2 m r2 c1 hr2 hc1
    · exact sliceMask8Row_mod2_eq_mod2 m r2 c2 hr2 hc2
    · exact sliceMask8Row_mod2_eq_mod2 m r2 c3 hr2 hc3
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · exact sliceMask8Row_mod2_eq_mod2 m r3 c0 hr3 hc0
    · exact sliceMask8Row_mod2_eq_mod2 m r3 c1 hr3 hc1
    · exact sliceMask8Row_mod2_eq_mod2 m r3 c2 hr3 hc2
    · exact sliceMask8Row_mod2_eq_mod2 m r3 c3 hr3 hc3

/-- `[R, 8, d >= 4]` linear-code theorem for `T_8`: in any rank-`R` `F2` decomposition `(U, V, W)`
    of `T_8`, the mode-1 generator map `m ↦ cw (U % 2) 8 m` assigns Hamming weight `>= 4`
    to every nonzero message `m in 1..255`. -/
theorem T8_F2_code_weight_ge_4 (R : Nat) (U V W : Nat → Nat → Int)
    (hDecomp : ∀ i j k, i < 8 → j < 8 → k < 8 → evalRank1 U V W R i j k % 2 = T_8 i j k % 2) :
    let G : Nat → Nat → Bool := fun a r => (U r a % 2) == 1
    ∀ m, 1 ≤ m → m < 2 ^ 8 → listCount (List.range R) (cw G 8 m) ≥ 4 := by
  intro G m hm1 hm2
  have hm256 : m < 256 := by simpa using hm2
  have hM := T8_all_255_slices_det4_one m hm1 hm256
  dsimp only at hM
  rcases hTup : getT8Minor m with ⟨r0, r1, r2, r3, c0, c1, c2, c3⟩
  rw [hTup] at hM
  obtain ⟨hr0, hr1, hr2, hr3, hc0, hc1, hc2, hc3, hDet⟩ := hM
  let R_idx : Nat → Nat := fun u => [r0, r1, r2, r3].getD u 0
  let C_idx : Nat → Nat := fun v => [c0, c1, c2, c3].getD v 0
  have hRb : ∀ u, u < 4 → R_idx u < 8 := by
    intro u hu
    rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) with rfl | rfl | rfl | rfl <;>
      simp [R_idx, hr0, hr1, hr2, hr3]
  have hCb : ∀ v, v < 4 → C_idx v < 8 := by
    intro v hv
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl | rfl <;>
      simp [C_idx, hc0, hc1, hc2, hc3]
  exact invertible_4x4_minor_implies_codeword_weight_ge_4 8 8 8 R T_8 U V W hDecomp
    m R_idx C_idx hRb hCb hDet

/-- Exact `F2` rank lower bound `rank_F2(T_8) >= 12` via the `[R, 8, d >= 4]` Griesmer bound. -/
theorem T8_rank_F2_ge_12 (R : Nat) (U V W : Nat → Nat → Int)
    (hDecomp : ∀ i j k, i < 8 → j < 8 → k < 8 → evalRank1 U V W R i j k % 2 = T_8 i j k % 2) :
    R ≥ 12 := by
  have hW := T8_F2_code_weight_ge_4 R U V W hDecomp
  have hGr := binary_griesmer_bound 8 R 4 (fun a r => (U r a % 2) == 1) hW
  rw [griesmer2_8_4] at hGr
  exact hGr

/-- Exact `F2` and `Z` rank lower bounds `rank_F2(T_res16) >= 12` and `rank_Z(T_res16) >= 12`,
    transferred from `T_8` via the Multilinear Tucker Projection Rank Lemma. -/
theorem Tres16_rank_F2_and_Z_ge_12 :
    (∀ R, R < 12 → ¬ ∃ U V W : Nat → Nat → Int,
      ∀ a b c, a < 16 → b < 16 → c < 16 → evalRank1 U V W R a b c % 2 = T_res16 a b c % 2) ∧
    (∀ R, R < 12 → ¬ ∃ U V W : Nat → Nat → Int,
      ∀ a b c, a < 16 → b < 16 → c < 16 → evalRank1 U V W R a b c = T_res16 a b c) := by
  have hNoT8 : ∀ R, R < 12 → ¬ ∃ U' V' W' : Nat → Nat → Int,
      ∀ i j k, i < 8 → j < 8 → k < 8 → evalRank1 U' V' W' R i j k % 2 = T_8 i j k % 2 := by
    intro R hR ⟨U', V', W', hDecomp⟩
    have := T8_rank_F2_ge_12 R U' V' W' hDecomp
    omega
  have hTransfer := fun R hR => rank_lb_of_tucker_proj 16 16 16 8 8 8 R PA8 PB8 PC8 T_res16 T_8
    proj_Tres16_eq_T8 (hNoT8 R hR)
  exact ⟨fun R hR => (hTransfer R hR).1, fun R hR => (hTransfer R hR).2⟩

-- ============================================================================
-- Section 8: Standard Axiom Checks
-- ============================================================================

#print axioms dyadic_balancing_k_r_invariant
#print axioms dyadic_balancing_trilinear_invariant
#print axioms deficit_ge_two_of_max
#print axioms tucker_projection_rank_int
#print axioms tucker_projection_rank_mod2
#print axioms dumas_k_max_eq_3
#print axioms dumas_8x_exact
#print axioms dumas_top8_cancel_mod2
#print axioms degroot_partition_k_r
#print axioms degroot_res16_exact
#print axioms degroot_32_plus_res16_eq_brent
#print axioms proj_2G0_eq_T4
#print axioms no_F2_rank4_decomp_2G0
#print axioms rank_F2_and_Z_2G0_ge_5
#print axioms proj_Tres16_eq_T8
#print axioms T8_all_255_slices_det4_one
#print axioms invertible_4x4_minor_implies_codeword_weight_ge_4
#print axioms binary_griesmer_bound
#print axioms T8_F2_code_weight_ge_4
#print axioms T8_rank_F2_ge_12
#print axioms Tres16_rank_F2_and_Z_ge_12
