import OMAStatements.S_mo_394892

/-!
# Proof of Restriction of Small Transformations (mo-394892)

Constructive, zero-`Classical.choice` proof of all four parts of `OMA.S_mo_394892.main`:
1. Atiyah flop geometry and smallness over an arbitrary field `K`.
2. Kovács's curve counterexample on the Atiyah flop, including a self-contained proof of
   polynomial Euclidean division, Bézout's identity, and the non-existence of any ring
   isomorphism `K[τ] ≅ K[τ^2, τ^3]` over any field `K` with `[DecidableEq K]`.
3. Kovács's smooth surface counterexample (where `Y'` is also smooth and normal).
4. Positive normalization uniqueness criterion in a function field `L`.
-/

namespace OMA.P_mo_394892

open OMA.S_mo_394892

-- ============================================================================
-- Section 1: Part 1 — Atiyah Flop Geometry and Smallness
-- ============================================================================

private theorem part1 (K : Type) [Field K] :
    (∀ p : K × K × K, OnQuadricCone (fX p) ∧ OnQuadricCone (gY p) ∧ fX (pX p) = gY (pY p)) ∧
    (∀ p : K × K × K, p.1 ≠ 0 →
      gY (flopXY p) = fX p ∧ fX (flopYX p) = gY p ∧
      flopYX (flopXY p) = p ∧ flopXY (flopYX p) = p) ∧
    (∀ p q : K × K × K, (p.1 ≠ 0 ∨ p.2.2 ≠ 0) → fX p = fX q → p = q) ∧
    (∀ p q : K × K × K, (p.1 ≠ 0 ∨ p.2.1 ≠ 0) → gY p = gY q → p = q) ∧
    (∀ v : K, fX (0, v, 0) = (0, 0, 0, 0)) ∧
    (∀ t : K, gY (0, 0, t) = (0, 0, 0, 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨x, v, w⟩
    refine ⟨?_, ?_, ?_⟩
    · change x * (w * v) = (x * v) * w
      rw [mul_comm w v, mul_assoc]
    · change x * (v * w) = v * (x * w)
      rw [mul_left_comm]
    · simp only [fX, gY, pX, pY, Prod.mk.injEq, true_and, and_true]
      rw [mul_right_comm]
  · intro ⟨x, v, w⟩ hx
    change x ≠ 0 at hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [gY, flopXY, fX, Prod.mk.injEq, true_and]
      refine ⟨?_, ?_⟩
      · calc (x * v) * (w * x⁻¹) = (x * v) * (x⁻¹ * w) := by rw [mul_comm w x⁻¹]
          _ = (x * x⁻¹) * (v * w) := by rw [mul_mul_mul_comm]
          _ = 1 * (v * w) := by rw [mul_inv_cancel₀ hx]
          _ = w * v := by rw [one_mul, mul_comm]
      · calc x * (w * x⁻¹) = x * (x⁻¹ * w) := by rw [mul_comm w x⁻¹]
          _ = (x * x⁻¹) * w := by rw [← mul_assoc]
          _ = 1 * w := by rw [mul_inv_cancel₀ hx]
          _ = w := one_mul _
    · simp only [fX, flopYX, gY, Prod.mk.injEq, true_and, and_true]
      refine ⟨?_, ?_⟩
      · calc (x * w) * (v * x⁻¹) = (x * w) * (x⁻¹ * v) := by rw [mul_comm v x⁻¹]
          _ = (x * x⁻¹) * (w * v) := by rw [mul_mul_mul_comm]
          _ = 1 * (w * v) := by rw [mul_inv_cancel₀ hx]
          _ = v * w := by rw [one_mul, mul_comm]
      · calc x * (v * x⁻¹) = x * (x⁻¹ * v) := by rw [mul_comm v x⁻¹]
          _ = (x * x⁻¹) * v := by rw [← mul_assoc]
          _ = 1 * v := by rw [mul_inv_cancel₀ hx]
          _ = v := one_mul _
    · simp only [flopYX, flopXY, Prod.mk.injEq, true_and]
      refine ⟨?_, ?_⟩
      · calc (x * v) * x⁻¹ = (x * x⁻¹) * v := by rw [mul_right_comm]
          _ = 1 * v := by rw [mul_inv_cancel₀ hx]
          _ = v := one_mul _
      · calc x * (w * x⁻¹) = x * (x⁻¹ * w) := by rw [mul_comm w x⁻¹]
          _ = (x * x⁻¹) * w := by rw [← mul_assoc]
          _ = 1 * w := by rw [mul_inv_cancel₀ hx]
          _ = w := one_mul _
    · simp only [flopXY, flopYX, Prod.mk.injEq, true_and]
      refine ⟨?_, ?_⟩
      · calc x * (v * x⁻¹) = x * (x⁻¹ * v) := by rw [mul_comm v x⁻¹]
          _ = (x * x⁻¹) * v := by rw [← mul_assoc]
          _ = 1 * v := by rw [mul_inv_cancel₀ hx]
          _ = v := one_mul _
      · calc (x * w) * x⁻¹ = (x * x⁻¹) * w := by rw [mul_right_comm]
          _ = 1 * w := by rw [mul_inv_cancel₀ hx]
          _ = w := one_mul _
  · intro ⟨x1, v1, w1⟩ ⟨x2, v2, w2⟩ hne hEq
    simp only [fX, Prod.mk.injEq] at hEq
    rcases hEq with ⟨hx, hwv, hxv, hw⟩
    subst hx; subst hw
    simp only [Prod.mk.injEq, true_and, and_true]
    rcases hne with hx | hw
    · exact mul_left_cancel₀ hx hxv
    · exact mul_left_cancel₀ hw hwv
  · intro ⟨x1, z1, t1⟩ ⟨x2, z2, t2⟩ hne hEq
    simp only [gY, Prod.mk.injEq] at hEq
    rcases hEq with ⟨hx, hzt, hz, hxt⟩
    subst hx; subst hz
    simp only [Prod.mk.injEq, true_and]
    rcases hne with hx | hz
    · exact mul_left_cancel₀ hx hxt
    · exact mul_left_cancel₀ hz hzt
  · intro v
    simp [fX]
  · intro t
    simp [gY]

-- ============================================================================
-- Section 2: Commutative Ring Structure on (Poly K, polyEquiv)
-- ============================================================================

private def polyNeg {K : Type} [Field K] : Poly K → Poly K
  | [] => []
  | a :: p => (-a) :: polyNeg p

private def polySub {K : Type} [Field K] (p q : Poly K) : Poly K :=
  polyAdd p (polyNeg q)

private def polyShift {K : Type} [Field K] : Nat → Poly K → Poly K
  | 0, p => p
  | k + 1, p => 0 :: polyShift k p

private theorem polyEquiv_refl {K : Type} [Field K] (p : Poly K) : polyEquiv p p :=
  fun _ => rfl

private theorem polyEquiv_symm {K : Type} [Field K] {p q : Poly K}
    (h : polyEquiv p q) : polyEquiv q p :=
  fun i => (h i).symm

private theorem polyEquiv_trans {K : Type} [Field K] {p q r : Poly K}
    (h1 : polyEquiv p q) (h2 : polyEquiv q r) : polyEquiv p r :=
  fun i => (h1 i).trans (h2 i)

private theorem polyCoeff_add {K : Type} [Field K] (p q : Poly K) (i : Nat) :
    polyCoeff (polyAdd p q) i = polyCoeff p i + polyCoeff q i := by
  induction p generalizing q i with
  | nil =>
    simp [polyAdd, polyCoeff]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyCoeff]
    | cons b q =>
      cases i with
      | zero => rfl
      | succ i => exact ih q i

private theorem polyCoeff_neg {K : Type} [Field K] (p : Poly K) (i : Nat) :
    polyCoeff (polyNeg p) i = -polyCoeff p i := by
  induction p generalizing i with
  | nil => simp [polyNeg, polyCoeff]
  | cons a p ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem polyCoeff_sub {K : Type} [Field K] (p q : Poly K) (i : Nat) :
    polyCoeff (polySub p q) i = polyCoeff p i - polyCoeff q i := by
  rw [polySub, polyCoeff_add, polyCoeff_neg, sub_eq_add_neg]

private theorem polyCoeff_smul {K : Type} [Field K] (c : K) (p : Poly K) (i : Nat) :
    polyCoeff (polySmul c p) i = c * polyCoeff p i := by
  induction p generalizing i with
  | nil => simp [polySmul, polyCoeff]
  | cons a p ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem polyCoeff_shift {K : Type} [Field K] (k : Nat) (p : Poly K) (i : Nat) :
    polyCoeff (polyShift k p) i = if i < k then 0 else polyCoeff p (i - k) := by
  induction k generalizing i with
  | zero => simp [polyShift]
  | succ k ih =>
    cases i with
    | zero => simp [polyShift, polyCoeff]
    | succ i =>
      simp only [polyShift, polyCoeff, ih i, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]

private theorem polyEquiv_cons {K : Type} [Field K] (a : K) {p q : Poly K}
    (h : polyEquiv p q) : polyEquiv (a :: p) (a :: q) := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact h i

private theorem polyEquiv_add {K : Type} [Field K] {p1 p2 q1 q2 : Poly K}
    (hp : polyEquiv p1 p2) (hq : polyEquiv q1 q2) :
    polyEquiv (polyAdd p1 q1) (polyAdd p2 q2) := by
  intro i
  rw [polyCoeff_add, polyCoeff_add, hp i, hq i]

private theorem polyEquiv_neg {K : Type} [Field K] {p q : Poly K}
    (h : polyEquiv p q) : polyEquiv (polyNeg p) (polyNeg q) := by
  intro i
  rw [polyCoeff_neg, polyCoeff_neg, h i]

private theorem polyEquiv_sub {K : Type} [Field K] {p1 p2 q1 q2 : Poly K}
    (hp : polyEquiv p1 p2) (hq : polyEquiv q1 q2) :
    polyEquiv (polySub p1 q1) (polySub p2 q2) :=
  polyEquiv_add hp (polyEquiv_neg hq)

private theorem polyEquiv_smul {K : Type} [Field K] (c : K) {p q : Poly K}
    (h : polyEquiv p q) : polyEquiv (polySmul c p) (polySmul c q) := by
  intro i
  rw [polyCoeff_smul, polyCoeff_smul, h i]

private theorem polyAdd_zero_left {K : Type} [Field K] (p : Poly K) :
    polyEquiv (polyAdd [] p) p := by
  intro i
  rw [polyCoeff_add, polyCoeff, zero_add]

private theorem polyAdd_zero_right {K : Type} [Field K] (p : Poly K) :
    polyEquiv (polyAdd p []) p := by
  intro i
  rw [polyCoeff_add, polyCoeff, add_zero]

private theorem polySub_self {K : Type} [Field K] (p : Poly K) :
    polyEquiv (polySub p p) [] := by
  intro i
  rw [polyCoeff_sub, sub_self, polyCoeff]

private theorem polyEquiv_of_sub_zero {K : Type} [Field K] {p q : Poly K}
    (h : polyEquiv (polySub p q) []) : polyEquiv p q := by
  intro i
  have hi := h i
  rw [polyCoeff_sub, polyCoeff] at hi
  exact sub_eq_zero.mp hi

private theorem polyEquiv_mul_right {K : Type} [Field K] (p : Poly K) {q1 q2 : Poly K}
    (hq : polyEquiv q1 q2) : polyEquiv (polyMul p q1) (polyMul p q2) := by
  induction p with
  | nil => exact polyEquiv_refl []
  | cons a p ih =>
    exact polyEquiv_add (polyEquiv_smul a hq) (polyEquiv_cons 0 ih)

private theorem polyMul_zero_right {K : Type} [Field K] (p : Poly K) :
    polyEquiv (polyMul p []) [] := by
  induction p with
  | nil => exact polyEquiv_refl []
  | cons a p ih =>
    intro i
    rw [polyMul, polyCoeff_add, polyCoeff_smul, polyCoeff, mul_zero, zero_add]
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem polyMul_cons_right {K : Type} [Field K] (p : Poly K) (b : K) (q : Poly K) :
    polyEquiv (polyMul p (b :: q)) (polyAdd (polySmul b p) (0 :: polyMul p q)) := by
  induction p with
  | nil =>
    intro i
    cases i <;> simp [polyMul, polyAdd, polySmul, polyCoeff]
  | cons a p ih =>
    intro i
    rw [polyMul, polyCoeff_add, polyCoeff_smul, polyCoeff_add, polyCoeff_smul]
    cases i with
    | zero =>
      simp [polyCoeff, mul_comm]
    | succ i =>
      simp only [polyCoeff]
      rw [ih i, polyCoeff_add, polyCoeff_smul, polyMul, polyCoeff_add, polyCoeff_smul]
      cases i with
      | zero =>
        simp [polyCoeff, add_comm]
      | succ i =>
        simp only [polyCoeff]
        rw [add_left_comm]

private theorem polyMul_comm {K : Type} [Field K] (p q : Poly K) :
    polyEquiv (polyMul p q) (polyMul q p) := by
  induction p with
  | nil => exact polyEquiv_symm (polyMul_zero_right q)
  | cons a p ih =>
    exact polyEquiv_trans
      (polyEquiv_add (polyEquiv_refl _) (polyEquiv_cons 0 ih))
      (polyEquiv_symm (polyMul_cons_right q a p))

private theorem polyEquiv_mul_left {K : Type} [Field K] {p1 p2 : Poly K}
    (hp : polyEquiv p1 p2) (q : Poly K) : polyEquiv (polyMul p1 q) (polyMul p2 q) :=
  polyEquiv_trans (polyMul_comm p1 q)
    (polyEquiv_trans (polyEquiv_mul_right q hp) (polyMul_comm q p2))

private theorem polyEquiv_mul {K : Type} [Field K] {p1 p2 q1 q2 : Poly K}
    (hp : polyEquiv p1 p2) (hq : polyEquiv q1 q2) :
    polyEquiv (polyMul p1 q1) (polyMul p2 q2) :=
  polyEquiv_trans (polyEquiv_mul_left hp q1) (polyEquiv_mul_right p2 hq)

private theorem polyMul_add_right {K : Type} [Field K] (p q r : Poly K) :
    polyEquiv (polyMul p (polyAdd q r)) (polyAdd (polyMul p q) (polyMul p r)) := by
  induction p with
  | nil => exact polyEquiv_refl []
  | cons a p ih =>
    intro i
    rw [polyMul, polyCoeff_add, polyCoeff_smul, polyCoeff_add, mul_add]
    rw [polyCoeff_add, polyMul, polyMul, polyCoeff_add, polyCoeff_add, polyCoeff_smul, polyCoeff_smul]
    cases i with
    | zero => simp [polyCoeff]
    | succ i =>
      simp only [polyCoeff]
      rw [ih i, polyCoeff_add]
      rw [add_assoc, add_left_comm (a * polyCoeff r (i + 1)), ← add_assoc]

private theorem polyMul_add_left {K : Type} [Field K] (p q r : Poly K) :
    polyEquiv (polyMul (polyAdd p q) r) (polyAdd (polyMul p r) (polyMul q r)) :=
  polyEquiv_trans (polyMul_comm (polyAdd p q) r)
    (polyEquiv_trans (polyMul_add_right r p q)
      (polyEquiv_add (polyMul_comm r p) (polyMul_comm r q)))

private theorem polyMul_smul_left {K : Type} [Field K] (c : K) (p q : Poly K) :
    polyEquiv (polyMul (polySmul c p) q) (polySmul c (polyMul p q)) := by
  induction p with
  | nil => exact polyEquiv_refl []
  | cons a p ih =>
    intro i
    rw [polySmul, polyMul, polyCoeff_add, polyCoeff_smul, polyCoeff_smul, polyMul,
      polyCoeff_add, polyCoeff_smul, mul_add, mul_assoc]
    cases i with
    | zero => simp [polyCoeff]
    | succ i =>
      simp only [polyCoeff]
      rw [ih i, polyCoeff_smul]

private theorem polyMul_smul_right {K : Type} [Field K] (c : K) (p q : Poly K) :
    polyEquiv (polyMul p (polySmul c q)) (polySmul c (polyMul p q)) :=
  polyEquiv_trans (polyMul_comm p (polySmul c q))
    (polyEquiv_trans (polyMul_smul_left c q p) (polyEquiv_smul c (polyMul_comm q p)))

private theorem polyMul_neg_left {K : Type} [Field K] (p q : Poly K) :
    polyEquiv (polyMul (polyNeg p) q) (polyNeg (polyMul p q)) := by
  have hneg : ∀ r : Poly K, polyEquiv (polyNeg r) (polySmul (-1) r) := by
    intro r i
    rw [polyCoeff_neg, polyCoeff_smul, neg_one_mul]
  exact polyEquiv_trans (polyEquiv_mul_left (hneg p) q)
    (polyEquiv_trans (polyMul_smul_left (-1) p q) (polyEquiv_symm (hneg (polyMul p q))))

private theorem polyMul_neg_right {K : Type} [Field K] (p q : Poly K) :
    polyEquiv (polyMul p (polyNeg q)) (polyNeg (polyMul p q)) :=
  polyEquiv_trans (polyMul_comm p (polyNeg q))
    (polyEquiv_trans (polyMul_neg_left q p) (polyEquiv_neg (polyMul_comm q p)))

private theorem polyMul_sub_left {K : Type} [Field K] (p q r : Poly K) :
    polyEquiv (polyMul (polySub p q) r) (polySub (polyMul p r) (polyMul q r)) :=
  polyEquiv_trans (polyMul_add_left p (polyNeg q) r)
    (polyEquiv_add (polyEquiv_refl _) (polyMul_neg_left q r))

private theorem polyMul_sub_right {K : Type} [Field K] (p q r : Poly K) :
    polyEquiv (polyMul p (polySub q r)) (polySub (polyMul p q) (polyMul p r)) :=
  polyEquiv_trans (polyMul_add_right p q (polyNeg r))
    (polyEquiv_add (polyEquiv_refl _) (polyMul_neg_right p r))

private theorem polyMul_cons_zero {K : Type} [Field K] (p q : Poly K) :
    polyEquiv (polyMul (0 :: p) q) (0 :: polyMul p q) := by
  intro i
  rw [polyMul, polyCoeff_add, polyCoeff_smul, zero_mul, zero_add]

private theorem polyMul_assoc {K : Type} [Field K] (p q r : Poly K) :
    polyEquiv (polyMul (polyMul p q) r) (polyMul p (polyMul q r)) := by
  induction p with
  | nil => exact polyEquiv_refl []
  | cons a p ih =>
    exact polyEquiv_trans (polyMul_add_left (polySmul a q) (0 :: polyMul p q) r)
      (polyEquiv_add (polyMul_smul_left a q r)
        (polyEquiv_trans (polyMul_cons_zero (polyMul p q) r) (polyEquiv_cons 0 ih)))

private theorem polyMul_const_left {K : Type} [Field K] (c : K) (p : Poly K) :
    polyEquiv (polyMul (polyConst c) p) (polySmul c p) := by
  intro i
  rw [polyConst, polyMul, polyCoeff_add, polyCoeff_smul]
  cases i with
  | zero => simp [polyCoeff]
  | succ i => simp [polyMul, polyCoeff]

private theorem polyMul_one_left {K : Type} [Field K] (p : Poly K) :
    polyEquiv (polyMul (polyConst 1) p) p := by
  intro i
  rw [polyMul_const_left 1 p i, polyCoeff_smul, one_mul]

private theorem polyMul_one_right {K : Type} [Field K] (p : Poly K) :
    polyEquiv (polyMul p (polyConst 1)) p :=
  polyEquiv_trans (polyMul_comm p (polyConst 1)) (polyMul_one_left p)

private theorem polyMul_shift_const {K : Type} [Field K] (k : Nat) (c : K) (p : Poly K) :
    polyEquiv (polyMul (polyShift k (polyConst c)) p) (polyShift k (polySmul c p)) := by
  induction k with
  | zero => exact polyMul_const_left c p
  | succ k ih =>
    exact polyEquiv_trans (polyMul_cons_zero (polyShift k (polyConst c)) p)
      (polyEquiv_cons 0 ih)

private theorem polyCoeff_mul_zero {K : Type} [Field K] (p q : Poly K) :
    polyCoeff (polyMul p q) 0 = polyCoeff p 0 * polyCoeff q 0 := by
  cases p with
  | nil => simp [polyMul, polyCoeff]
  | cons a p =>
    rw [polyMul, polyCoeff_add, polyCoeff_smul]
    simp [polyCoeff]

private theorem polyCoeff_mul_one {K : Type} [Field K] (p q : Poly K) :
    polyCoeff (polyMul p q) 1 = polyCoeff p 0 * polyCoeff q 1 + polyCoeff p 1 * polyCoeff q 0 := by
  cases p with
  | nil => simp [polyMul, polyCoeff]
  | cons a p =>
    rw [polyMul, polyCoeff_add, polyCoeff_smul]
    simp only [polyCoeff]
    rw [polyCoeff_mul_zero]

-- ============================================================================
-- Section 3: Normalization, Degree, Integral Domain, Euclidean Division & Bézout
-- ============================================================================

private def polyTrim {K : Type} [Field K] [DecidableEq K] : Poly K → Poly K
  | [] => []
  | a :: p =>
    let p' := polyTrim p
    if p' = [] ∧ a = 0 then [] else a :: p'

private def polyLen {K : Type} [Field K] [DecidableEq K] (p : Poly K) : Nat :=
  (polyTrim p).length

private theorem polyTrim_equiv {K : Type} [Field K] [DecidableEq K] (p : Poly K) :
    polyEquiv (polyTrim p) p := by
  induction p with
  | nil => exact polyEquiv_refl []
  | cons a p ih =>
    simp only [polyTrim]
    split_ifs with h
    · rcases h with ⟨hp, ha⟩
      intro i
      cases i with
      | zero => simp [polyCoeff, ha]
      | succ i =>
        have hi := ih i
        rw [hp] at hi
        exact hi
    · exact polyEquiv_cons a ih

private theorem polyCoeff_eq_zero_of_ge_length {K : Type} [Field K] (p : Poly K) (i : Nat)
    (hi : p.length ≤ i) : polyCoeff p i = 0 := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih =>
    cases i with
    | zero => exact absurd hi (Nat.not_le_of_gt (Nat.succ_pos _))
    | succ i => exact ih i (Nat.le_of_succ_le_succ hi)

private theorem polyTrim_eq_nil_of_equiv_nil {K : Type} [Field K] [DecidableEq K] (p : Poly K)
    (h : polyEquiv p []) : polyTrim p = [] := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha : a = 0 := h 0
    have hp : polyEquiv p [] := fun i => h (i + 1)
    have hpt : polyTrim p = [] := ih hp
    simp [polyTrim, hpt, ha]

private theorem polyTrim_eq_nil_iff {K : Type} [Field K] [DecidableEq K] (p : Poly K) :
    polyTrim p = [] ↔ polyEquiv p [] := by
  constructor
  · intro h i
    rw [← polyTrim_equiv p i, h]
  · exact polyTrim_eq_nil_of_equiv_nil p

private theorem polyLen_eq_zero_iff {K : Type} [Field K] [DecidableEq K] (p : Poly K) :
    polyLen p = 0 ↔ polyEquiv p [] := by
  rw [polyLen, List.length_eq_zero_iff, polyTrim_eq_nil_iff]

private theorem polyTrim_top_ne_zero {K : Type} [Field K] [DecidableEq K] (p : Poly K)
    (h : polyTrim p ≠ []) : polyCoeff (polyTrim p) ((polyTrim p).length - 1) ≠ 0 := by
  induction p with
  | nil => exact absurd rfl h
  | cons a p ih =>
    simp only [polyTrim] at h ⊢
    split_ifs at h ⊢ with hcond
    · exact absurd rfl h
    · by_cases hpt : polyTrim p = []
      · simp only [hpt, List.length_cons, List.length_nil, Nat.add_sub_cancel, polyCoeff]
        intro ha
        exact hcond ⟨hpt, ha⟩
      · have hpos : 0 < (polyTrim p).length := by
          cases hlist : polyTrim p with
          | nil => exact absurd hlist hpt
          | cons _ _ => exact Nat.succ_pos _
        have hlen : (a :: polyTrim p).length - 1 = ((polyTrim p).length - 1) + 1 := by
          simp only [List.length_cons]
          omega
        rw [hlen, polyCoeff]
        exact ih hpt

private theorem polyCoeff_top_ne_zero {K : Type} [Field K] [DecidableEq K] (p : Poly K)
    (h : ¬ polyEquiv p []) : polyCoeff p (polyLen p - 1) ≠ 0 := by
  have ht : polyTrim p ≠ [] := fun hnil => h ((polyTrim_eq_nil_iff p).mp hnil)
  rw [← polyTrim_equiv p (polyLen p - 1)]
  exact polyTrim_top_ne_zero p ht

private theorem polyCoeff_eq_zero_of_ge_polyLen {K : Type} [Field K] [DecidableEq K]
    (p : Poly K) (i : Nat) (hi : polyLen p ≤ i) : polyCoeff p i = 0 := by
  rw [← polyTrim_equiv p i]
  exact polyCoeff_eq_zero_of_ge_length (polyTrim p) i hi

private theorem polyLen_le_of_vanish {K : Type} [Field K] [DecidableEq K]
    (p : Poly K) (n : Nat) (h : ∀ i, n ≤ i → polyCoeff p i = 0) : polyLen p ≤ n := by
  by_cases h0 : polyEquiv p []
  · rw [(polyLen_eq_zero_iff p).mpr h0]
    exact Nat.zero_le n
  · by_contra hgt
    have hle : n ≤ polyLen p - 1 := by
      have hpos : 0 < polyLen p := Nat.pos_of_ne_zero (fun hz => h0 ((polyLen_eq_zero_iff p).mp hz))
      omega
    exact polyCoeff_top_ne_zero p h0 (h (polyLen p - 1) hle)

private theorem polyLen_congr {K : Type} [Field K] [DecidableEq K] {p q : Poly K}
    (h : polyEquiv p q) : polyLen p = polyLen q := by
  apply Nat.le_antisymm
  · apply polyLen_le_of_vanish
    intro i hi
    rw [h i]
    exact polyCoeff_eq_zero_of_ge_polyLen q i hi
  · apply polyLen_le_of_vanish
    intro i hi
    rw [← h i]
    exact polyCoeff_eq_zero_of_ge_polyLen p i hi

private theorem polyCoeff_mul_top {K : Type} [Field K] (p q : Poly K) (dp dq : Nat)
    (hp : ∀ k, dp < k → polyCoeff p k = 0)
    (hq : ∀ m, dq < m → polyCoeff q m = 0) :
    (∀ i, dp + dq < i → polyCoeff (polyMul p q) i = 0) ∧
    polyCoeff (polyMul p q) (dp + dq) = polyCoeff p dp * polyCoeff q dq := by
  induction p generalizing dp with
  | nil =>
    exact ⟨fun _ _ => rfl, by simp [polyMul, polyCoeff]⟩
  | cons a p ih =>
    cases dp with
    | zero =>
      have hp0 : polyEquiv p [] := fun k => hp (k + 1) (Nat.succ_pos k)
      have hpmul : polyEquiv (polyMul p q) [] :=
        polyEquiv_trans (polyEquiv_mul_left hp0 q) (polyEquiv_refl [])
      constructor
      · intro i hi
        have hiq : dq < i := by omega
        rw [polyMul, polyCoeff_add, polyCoeff_smul, hq i hiq, mul_zero, zero_add]
        cases i with
        | zero => exact absurd hiq (Nat.not_lt_zero _)
        | succ i => exact hpmul i
      · rw [Nat.zero_add, polyMul, polyCoeff_add, polyCoeff_smul]
        cases dq with
        | zero => simp [polyCoeff]
        | succ dq =>
          simp only [polyCoeff]
          rw [hpmul dq, polyCoeff, add_zero]
    | succ dp =>
      have hp' : ∀ k, dp < k → polyCoeff p k = 0 := fun k hk => hp (k + 1) (Nat.succ_lt_succ hk)
      obtain ⟨ih_gt, ih_eq⟩ := ih dp hp'
      constructor
      · intro i hi
        cases i with
        | zero => exact absurd hi (Nat.not_lt_zero _)
        | succ i =>
          have hi' : dp + dq < i := by omega
          have hiq : dq < i + 1 := by omega
          rw [polyMul, polyCoeff_add, polyCoeff_smul, hq (i + 1) hiq, mul_zero, zero_add]
          exact ih_gt i hi'
      · have hidx : dp + 1 + dq = (dp + dq) + 1 := by omega
        have hiq : dq < (dp + dq) + 1 := by omega
        rw [hidx, polyMul, polyCoeff_add, polyCoeff_smul, hq ((dp + dq) + 1) hiq, mul_zero, zero_add]
        exact ih_eq

private theorem polyMul_eq_zero {K : Type} [Field K] [DecidableEq K] {p q : Poly K}
    (h : polyEquiv (polyMul p q) []) : polyEquiv p [] ∨ polyEquiv q [] := by
  by_cases hp : polyEquiv p []
  · exact Or.inl hp
  · by_cases hq : polyEquiv q []
    · exact Or.inr hq
    · exfalso
      have hp_pos : 0 < polyLen p := Nat.pos_of_ne_zero (fun hz => hp ((polyLen_eq_zero_iff p).mp hz))
      have hq_pos : 0 < polyLen q := Nat.pos_of_ne_zero (fun hz => hq ((polyLen_eq_zero_iff q).mp hz))
      let dp := polyLen p - 1
      let dq := polyLen q - 1
      have hvp : ∀ k, dp < k → polyCoeff p k = 0 := fun k hk =>
        polyCoeff_eq_zero_of_ge_polyLen p k (by omega)
      have hvq : ∀ m, dq < m → polyCoeff q m = 0 := fun m hm =>
        polyCoeff_eq_zero_of_ge_polyLen q m (by omega)
      have htop := (polyCoeff_mul_top p q dp dq hvp hvq).2
      have hzero : polyCoeff (polyMul p q) (dp + dq) = 0 := h (dp + dq)
      rw [hzero] at htop
      have hne : polyCoeff p dp * polyCoeff q dq ≠ 0 :=
        mul_ne_zero (polyCoeff_top_ne_zero p hp) (polyCoeff_top_ne_zero q hq)
      exact hne htop.symm

private theorem polyMul_left_cancel {K : Type} [Field K] [DecidableEq K] {p q1 q2 : Poly K}
    (hp : ¬ polyEquiv p []) (h : polyEquiv (polyMul p q1) (polyMul p q2)) :
    polyEquiv q1 q2 := by
  have hsub : polyEquiv (polyMul p (polySub q1 q2)) [] :=
    polyEquiv_trans (polyMul_sub_right p q1 q2)
      (polyEquiv_trans (polyEquiv_sub h (polyEquiv_refl _)) (polySub_self _))
  rcases polyMul_eq_zero hsub with h0 | hq
  · exact absurd h0 hp
  · exact polyEquiv_of_sub_zero hq

private theorem polyLen_mul {K : Type} [Field K] [DecidableEq K] {p q : Poly K}
    (hp : ¬ polyEquiv p []) (hq : ¬ polyEquiv q []) :
    polyLen (polyMul p q) = polyLen p + polyLen q - 1 := by
  have hp_pos : 0 < polyLen p := Nat.pos_of_ne_zero (fun hz => hp ((polyLen_eq_zero_iff p).mp hz))
  have hq_pos : 0 < polyLen q := Nat.pos_of_ne_zero (fun hz => hq ((polyLen_eq_zero_iff q).mp hz))
  let dp := polyLen p - 1
  let dq := polyLen q - 1
  have hvp : ∀ k, dp < k → polyCoeff p k = 0 := fun k hk =>
    polyCoeff_eq_zero_of_ge_polyLen p k (by omega)
  have hvq : ∀ m, dq < m → polyCoeff q m = 0 := fun m hm =>
    polyCoeff_eq_zero_of_ge_polyLen q m (by omega)
  obtain ⟨hgt, heq⟩ := polyCoeff_mul_top p q dp dq hvp hvq
  have hle : polyLen (polyMul p q) ≤ dp + dq + 1 := by
    apply polyLen_le_of_vanish
    intro i hi
    exact hgt i (by omega)
  have hne : polyCoeff (polyMul p q) (dp + dq) ≠ 0 := by
    rw [heq]
    exact mul_ne_zero (polyCoeff_top_ne_zero p hp) (polyCoeff_top_ne_zero q hq)
  have hge : dp + dq + 1 ≤ polyLen (polyMul p q) := by
    by_contra hlt
    exact hne (polyCoeff_eq_zero_of_ge_polyLen (polyMul p q) (dp + dq) (by omega))
  omega

private theorem poly_unit_eq_const {K : Type} [Field K] [DecidableEq K] {u v : Poly K}
    (h : polyEquiv (polyMul u v) (polyConst 1)) :
    ∃ c : K, c ≠ 0 ∧ polyEquiv u (polyConst c) := by
  have h1ne : ¬ polyEquiv (polyConst (1 : K)) [] := by
    intro h0
    have := h0 0
    exact one_ne_zero this
  have hu : ¬ polyEquiv u [] := by
    intro h0
    exact h1ne (polyEquiv_trans (polyEquiv_symm h) (polyEquiv_mul_left h0 v))
  have hv : ¬ polyEquiv v [] := by
    intro h0
    exact h1ne (polyEquiv_trans (polyEquiv_symm h)
      (polyEquiv_trans (polyEquiv_mul_right u h0) (polyMul_zero_right u)))
  have hlen1 : polyLen (polyConst (1 : K)) = 1 := by
    simp [polyLen, polyConst, polyTrim]
  have hmul_len : polyLen u + polyLen v - 1 = 1 := by
    rw [← polyLen_mul hu hv, polyLen_congr h, hlen1]
  have hu_pos : 0 < polyLen u := Nat.pos_of_ne_zero (fun hz => hu ((polyLen_eq_zero_iff u).mp hz))
  have hv_pos : 0 < polyLen v := Nat.pos_of_ne_zero (fun hz => hv ((polyLen_eq_zero_iff v).mp hz))
  have hu_len : polyLen u = 1 := by omega
  refine ⟨polyCoeff u 0, ?_, ?_⟩
  · have htop := polyCoeff_top_ne_zero u hu
    rw [hu_len] at htop
    exact htop
  · intro i
    cases i with
    | zero => rfl
    | succ i =>
      rw [polyConst, polyCoeff, polyCoeff]
      exact polyCoeff_eq_zero_of_ge_polyLen u (i + 1) (by omega)

/-- Euclidean division with remainder in `K[τ]`. -/
private theorem polyDivMod_exists {K : Type} [Field K] [DecidableEq K] (a b : Poly K)
    (hb : ¬ polyEquiv b []) :
    ∃ q r : Poly K, polyEquiv a (polyAdd (polyMul q b) r) ∧ polyLen r < polyLen b := by
  suffices ∀ n : Nat, ∀ a : Poly K, polyLen a ≤ n →
      ∃ q r : Poly K, polyEquiv a (polyAdd (polyMul q b) r) ∧ polyLen r < polyLen b from
    this (polyLen a) a (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro a ha
    have h0 : polyEquiv a [] := (polyLen_eq_zero_iff a).mp (Nat.eq_zero_of_le_zero ha)
    have hb_pos : 0 < polyLen b := Nat.pos_of_ne_zero (fun hz => hb ((polyLen_eq_zero_iff b).mp hz))
    exact ⟨[], [], h0, by rw [(polyLen_eq_zero_iff []).mpr (polyEquiv_refl [])]; exact hb_pos⟩
  | succ n ih =>
    intro a ha
    by_cases hlt : polyLen a < polyLen b
    · exact ⟨[], a, polyEquiv_symm (polyAdd_zero_left a), hlt⟩
    · have hb_pos : 0 < polyLen b := Nat.pos_of_ne_zero (fun hz => hb ((polyLen_eq_zero_iff b).mp hz))
      have ha_pos : 0 < polyLen a := by omega
      let da := polyLen a - 1
      let db := polyLen b - 1
      let la := polyCoeff a da
      let lb := polyCoeff b db
      have hlb : lb ≠ 0 := polyCoeff_top_ne_zero b hb
      let c := la * lb⁻¹
      let t := polyShift (da - db) (polyConst c)
      let a' := polySub a (polyMul t b)
      have ha'_len : polyLen a' ≤ n := by
        apply polyLen_le_of_vanish
        intro i hi
        rw [polyCoeff_sub, polyMul_shift_const (da - db) c b i, polyCoeff_shift]
        have hnotlt : ¬ (i < da - db) := by omega
        rw [if_neg hnotlt, polyCoeff_smul]
        by_cases hieq : i = da
        · subst hieq
          have hsub : da - (da - db) = db := by omega
          rw [hsub]
          show la - (la * lb⁻¹) * lb = 0
          rw [mul_assoc, inv_mul_cancel₀ hlb, mul_one, sub_self]
        · have higt : polyLen a ≤ i := by omega
          have hbigt : polyLen b ≤ i - (da - db) := by omega
          rw [polyCoeff_eq_zero_of_ge_polyLen a i higt,
            polyCoeff_eq_zero_of_ge_polyLen b (i - (da - db)) hbigt, mul_zero, sub_self]
      obtain ⟨q', r, hqr, hrlen⟩ := ih a' ha'_len
      refine ⟨polyAdd t q', r, ?_, hrlen⟩
      intro i
      have hi1 := hqr i
      rw [polyCoeff_sub, polyCoeff_add] at hi1
      rw [polyCoeff_add, polyMul_add_left t q' b i, polyCoeff_add]
      calc polyCoeff a i
          = polyCoeff (polyMul t b) i + (polyCoeff a i - polyCoeff (polyMul t b) i) := by
              rw [add_sub_cancel]
        _ = polyCoeff (polyMul t b) i + (polyCoeff (polyMul q' b) i + polyCoeff r i) := by
              rw [hi1]
        _ = polyCoeff (polyMul t b) i + polyCoeff (polyMul q' b) i + polyCoeff r i := by
              rw [add_assoc]

private def polyDivides {K : Type} [Field K] (d p : Poly K) : Prop :=
  ∃ q : Poly K, polyEquiv p (polyMul d q)

/-- Euclidean Bézout GCD identity in `K[τ]`. -/
private theorem polyBezout {K : Type} [Field K] [DecidableEq K] (u v : Poly K) :
    ∃ d a b : Poly K,
      polyDivides d u ∧ polyDivides d v ∧ polyEquiv (polyAdd (polyMul a u) (polyMul b v)) d := by
  suffices ∀ n : Nat, ∀ u v : Poly K, polyLen v ≤ n →
      ∃ d a b : Poly K,
        polyDivides d u ∧ polyDivides d v ∧ polyEquiv (polyAdd (polyMul a u) (polyMul b v)) d from
    this (polyLen v) u v (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro u v hv
    have hv0 : polyEquiv v [] := (polyLen_eq_zero_iff v).mp (Nat.eq_zero_of_le_zero hv)
    refine ⟨u, polyConst 1, [], ⟨polyConst 1, polyEquiv_symm (polyMul_one_right u)⟩,
      ⟨[], polyEquiv_trans hv0 (polyEquiv_symm (polyMul_zero_right u))⟩, ?_⟩
    exact polyEquiv_trans (polyEquiv_add (polyMul_one_left u) (polyEquiv_refl []))
      (polyAdd_zero_right u)
  | succ n ih =>
    intro u v hv
    by_cases hv0 : polyEquiv v []
    · refine ⟨u, polyConst 1, [], ⟨polyConst 1, polyEquiv_symm (polyMul_one_right u)⟩,
        ⟨[], polyEquiv_trans hv0 (polyEquiv_symm (polyMul_zero_right u))⟩, ?_⟩
      exact polyEquiv_trans (polyEquiv_add (polyMul_one_left u) (polyEquiv_refl []))
        (polyAdd_zero_right u)
    · obtain ⟨q, r, huqr, hrlen⟩ := polyDivMod_exists u v hv0
      obtain ⟨d, a', b', ⟨kv, hkv⟩, ⟨kr, hkr⟩, hbez⟩ := ih v r (by omega)
      refine ⟨d, b', polySub a' (polyMul b' q), ?_, ⟨kv, hkv⟩, ?_⟩
      · refine ⟨polyAdd (polyMul q kv) kr, ?_⟩
        exact polyEquiv_trans huqr
          (polyEquiv_trans
            (polyEquiv_add (polyEquiv_trans (polyEquiv_mul_right q hkv)
              (polyEquiv_trans (polyEquiv_symm (polyMul_assoc q d kv))
                (polyEquiv_trans (polyEquiv_mul_left (polyMul_comm q d) kv)
                  (polyMul_assoc d q kv)))) hkr)
            (polyEquiv_symm (polyMul_add_right d (polyMul q kv) kr)))
      · have hbez' : polyEquiv (polyAdd (polyMul b' u) (polyMul (polySub a' (polyMul b' q)) v))
            (polyAdd (polyMul a' v) (polyMul b' r)) := by
          intro i
          have h1 := polyEquiv_mul_right b' huqr i
          rw [polyMul_add_right b' (polyMul q v) r i, polyCoeff_add] at h1
          have h2 := polyMul_sub_left a' (polyMul b' q) v i
          have h3 := polyMul_assoc b' q v i
          rw [polyCoeff_add, h1, h2, polyCoeff_sub, h3, polyCoeff_add]
          let X := polyCoeff (polyMul b' (polyMul q v)) i
          let Y := polyCoeff (polyMul b' r) i
          let Z := polyCoeff (polyMul a' v) i
          show (X + Y) + (Z - X) = Z + Y
          rw [sub_eq_add_neg, add_comm X Y, add_assoc Y X, add_left_comm X Z (-X),
            add_neg_cancel, add_zero, add_comm]
        exact polyEquiv_trans hbez' hbez

/-- In `K[τ]`, every nonzero solution to `u^3 = v^2` admits `w` with `w^2 = u` and `w^3 = v`. -/
private theorem poly_cube_eq_sq_exists_root {K : Type} [Field K] [DecidableEq K]
    {u v : Poly K} (hu : ¬ polyEquiv u [])
    (heq : polyEquiv (polyMul u (polyMul u u)) (polyMul v v)) :
    ∃ w : Poly K, polyEquiv (polyMul w w) u ∧ polyEquiv (polyMul w (polyMul w w)) v := by
  obtain ⟨d, a, b, ⟨u1, hu1⟩, ⟨v1, hv1⟩, hbez⟩ := polyBezout u v
  have hd : ¬ polyEquiv d [] := by
    intro hd0
    exact hu (polyEquiv_trans hu1 (polyEquiv_mul_left hd0 u1))
  have hcoprime : polyEquiv (polyAdd (polyMul a u1) (polyMul b v1)) (polyConst 1) := by
    apply polyMul_left_cancel hd
    exact polyEquiv_trans (polyMul_add_right d (polyMul a u1) (polyMul b v1))
      (polyEquiv_trans
        (polyEquiv_add
          (polyEquiv_trans (polyEquiv_symm (polyMul_assoc d a u1))
            (polyEquiv_trans (polyEquiv_mul_left (polyMul_comm d a) u1)
              (polyEquiv_trans (polyMul_assoc a d u1)
                (polyEquiv_mul_right a (polyEquiv_symm hu1)))))
          (polyEquiv_trans (polyEquiv_symm (polyMul_assoc d b v1))
            (polyEquiv_trans (polyEquiv_mul_left (polyMul_comm d b) v1)
              (polyEquiv_trans (polyMul_assoc b d v1)
                (polyEquiv_mul_right b (polyEquiv_symm hv1))))))
        (polyEquiv_trans hbez (polyEquiv_symm (polyMul_one_right d))))
  have hd2 : ¬ polyEquiv (polyMul d d) [] := fun h0 =>
    (polyMul_eq_zero h0).elim hd hd
  have hu3_eq : polyEquiv (polyMul u (polyMul u u))
      (polyMul (polyMul d d) (polyMul d (polyMul u1 (polyMul u1 u1)))) := by
    have h1 : polyEquiv (polyMul u u) (polyMul (polyMul d d) (polyMul u1 u1)) :=
      polyEquiv_trans (polyEquiv_mul hu1 hu1)
        (polyEquiv_trans (polyMul_assoc d u1 (polyMul d u1))
          (polyEquiv_trans (polyEquiv_mul_right d
            (polyEquiv_trans (polyEquiv_symm (polyMul_assoc u1 d u1))
              (polyEquiv_trans (polyEquiv_mul_left (polyMul_comm u1 d) u1)
                (polyMul_assoc d u1 u1))))
            (polyEquiv_symm (polyMul_assoc d d (polyMul u1 u1)))))
    exact polyEquiv_trans (polyEquiv_mul hu1 h1)
      (polyEquiv_trans (polyMul_assoc d u1 (polyMul (polyMul d d) (polyMul u1 u1)))
        (polyEquiv_trans (polyEquiv_mul_right d
          (polyEquiv_trans (polyEquiv_symm (polyMul_assoc u1 (polyMul d d) (polyMul u1 u1)))
            (polyEquiv_trans (polyEquiv_mul_left (polyMul_comm u1 (polyMul d d)) (polyMul u1 u1))
              (polyMul_assoc (polyMul d d) u1 (polyMul u1 u1)))))
          (polyEquiv_trans (polyEquiv_symm (polyMul_assoc d (polyMul d d) (polyMul u1 (polyMul u1 u1))))
            (polyEquiv_trans (polyEquiv_mul_left (polyMul_comm d (polyMul d d)) (polyMul u1 (polyMul u1 u1)))
              (polyMul_assoc (polyMul d d) d (polyMul u1 (polyMul u1 u1)))))))
  have hv2_eq : polyEquiv (polyMul v v) (polyMul (polyMul d d) (polyMul v1 v1)) :=
    polyEquiv_trans (polyEquiv_mul hv1 hv1)
      (polyEquiv_trans (polyMul_assoc d v1 (polyMul d v1))
        (polyEquiv_trans (polyEquiv_mul_right d
          (polyEquiv_trans (polyEquiv_symm (polyMul_assoc v1 d v1))
            (polyEquiv_trans (polyEquiv_mul_left (polyMul_comm v1 d) v1)
              (polyMul_assoc d v1 v1))))
          (polyEquiv_symm (polyMul_assoc d d (polyMul v1 v1)))))
  have hdu1_v1 : polyEquiv (polyMul d (polyMul u1 (polyMul u1 u1))) (polyMul v1 v1) :=
    polyMul_left_cancel hd2 (polyEquiv_trans (polyEquiv_symm hu3_eq) (polyEquiv_trans heq hv2_eq))
  have hu1_div_v1sq : polyDivides u1 (polyMul v1 v1) := by
    refine ⟨polyMul d (polyMul u1 u1), ?_⟩
    exact polyEquiv_trans (polyEquiv_symm hdu1_v1)
      (polyEquiv_trans (polyEquiv_symm (polyMul_assoc d u1 (polyMul u1 u1)))
        (polyEquiv_trans (polyEquiv_mul_left (polyMul_comm d u1) (polyMul u1 u1))
          (polyMul_assoc u1 d (polyMul u1 u1))))
  obtain ⟨q1, hq1⟩ := hu1_div_v1sq
  have hu1_div_v1 : polyDivides u1 v1 := by
    refine ⟨polyAdd (polyMul a v1) (polyMul b q1), ?_⟩
    have h1 := polyEquiv_mul_left hcoprime v1
    have h2 : polyEquiv (polyMul (polyAdd (polyMul a u1) (polyMul b v1)) v1)
        (polyMul u1 (polyAdd (polyMul a v1) (polyMul b q1))) :=
      polyEquiv_trans (polyMul_add_left (polyMul a u1) (polyMul b v1) v1)
        (polyEquiv_trans
          (polyEquiv_add
            (polyEquiv_trans (polyEquiv_mul_left (polyMul_comm a u1) v1)
              (polyMul_assoc u1 a v1))
            (polyEquiv_trans (polyMul_assoc b v1 v1)
              (polyEquiv_trans (polyEquiv_mul_right b hq1)
                (polyEquiv_trans (polyEquiv_symm (polyMul_assoc b u1 q1))
                  (polyEquiv_trans (polyEquiv_mul_left (polyMul_comm b u1) q1)
                    (polyMul_assoc u1 b q1))))))
          (polyEquiv_symm (polyMul_add_right u1 (polyMul a v1) (polyMul b q1))))
    exact polyEquiv_trans (polyEquiv_symm (polyMul_one_left v1))
      (polyEquiv_trans (polyEquiv_symm h1) h2)
  obtain ⟨q2, hq2⟩ := hu1_div_v1
  have hu1_unit : polyEquiv (polyMul u1 (polyAdd a (polyMul b q2))) (polyConst 1) := by
    refine polyEquiv_trans ?_ hcoprime
    exact polyEquiv_trans (polyMul_add_right u1 a (polyMul b q2))
      (polyEquiv_add (polyMul_comm u1 a)
        (polyEquiv_trans (polyEquiv_symm (polyMul_assoc u1 b q2))
          (polyEquiv_trans (polyEquiv_mul_left (polyMul_comm u1 b) q2)
            (polyEquiv_trans (polyMul_assoc b u1 q2)
              (polyEquiv_mul_right b (polyEquiv_symm hq2))))))
  obtain ⟨c, hc, hu1c⟩ := poly_unit_eq_const hu1_unit
  have hdu_c : polyEquiv u (polySmul c d) :=
    polyEquiv_trans hu1
      (polyEquiv_trans (polyEquiv_mul_right d hu1c)
        (polyEquiv_trans (polyMul_comm d (polyConst c)) (polyMul_const_left c d)))
  have hw2 : polyEquiv (polyMul (polySmul c⁻¹ v1) (polySmul c⁻¹ v1)) u := by
    have h1 : polyEquiv (polyMul (polySmul c⁻¹ v1) (polySmul c⁻¹ v1))
        (polySmul (c⁻¹ * c⁻¹) (polyMul v1 v1)) := by
      intro i
      rw [polyMul_smul_left c⁻¹ v1 (polySmul c⁻¹ v1) i, polyCoeff_smul,
        polyMul_smul_right c⁻¹ v1 v1 i, polyCoeff_smul, polyCoeff_smul, mul_assoc]
    have h2 : polyEquiv (polyMul d (polyMul u1 (polyMul u1 u1))) (polySmul (c * (c * c)) d) := by
      have h3 : polyEquiv (polyMul u1 (polyMul u1 u1)) (polyConst (c * (c * c))) := by
        have h2' : polyEquiv (polyMul u1 u1) (polyConst (c * c)) := by
          intro j
          rw [polyEquiv_mul hu1c hu1c j, polyMul_const_left c (polyConst c) j, polyCoeff_smul]
          cases j <;> simp [polyConst, polyCoeff]
        intro j
        rw [polyEquiv_mul hu1c h2' j, polyMul_const_left c (polyConst (c * c)) j, polyCoeff_smul]
        cases j <;> simp [polyConst, polyCoeff]
      exact polyEquiv_trans (polyEquiv_mul_right d h3)
        (polyEquiv_trans (polyMul_comm d (polyConst (c * (c * c))))
          (polyMul_const_left (c * (c * c)) d))
    intro i
    rw [h1 i, polyCoeff_smul, ← hdu1_v1 i, h2 i, polyCoeff_smul, hdu_c i, polyCoeff_smul, ← mul_assoc]
    congr 1
    calc c⁻¹ * c⁻¹ * (c * (c * c))
        = (c⁻¹ * c) * ((c⁻¹ * c) * c) := by
            rw [mul_assoc, mul_left_comm c⁻¹ c (c * c), ← mul_assoc c⁻¹ c c, ← mul_assoc]
      _ = 1 * (1 * c) := by rw [inv_mul_cancel₀ hc]
      _ = c := by rw [one_mul, one_mul]
  refine ⟨polySmul c⁻¹ v1, hw2, ?_⟩
  intro i
  rw [polyEquiv_mul_right (polySmul c⁻¹ v1) hw2 i,
    polyEquiv_mul_right (polySmul c⁻¹ v1) hdu_c i,
    polyMul_smul_left c⁻¹ v1 (polySmul c d) i, polyCoeff_smul,
    polyMul_smul_right c v1 d i, polyCoeff_smul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul,
    polyMul_comm v1 d i, ← hv1 i]

/-- No ring isomorphism exists between `K[τ]` and the cuspidal cubic ring `K[τ^2, τ^3]`. -/
private theorem no_ring_iso_to_cusp (K : Type) [Field K] [DecidableEq K] :
    ¬ Nonempty (RingIsoToCusp K) := by
  rintro ⟨iso⟩
  let uC : Poly K := polyMul (polyX K) (polyX K)
  let vC : Poly K := polyMul (polyX K) uC
  have huC_mem : InCuspRing uC := by
    show polyCoeff (polyMul (polyX K) (polyX K)) 1 = 0
    rw [polyCoeff_mul_one]
    simp [polyX, polyCoeff]
  have hvC_mem : InCuspRing vC := by
    show polyCoeff (polyMul (polyX K) (polyMul (polyX K) (polyX K))) 1 = 0
    rw [polyCoeff_mul_one, polyCoeff_mul_zero, huC_mem]
    simp [polyX, polyCoeff]
  let u : Poly K := iso.invFun uC
  let v : Poly K := iso.invFun vC
  have htu : polyEquiv (iso.toFun u) uC := iso.right_inv uC huC_mem
  have htv : polyEquiv (iso.toFun v) vC := iso.right_inv vC hvC_mem
  have hinj : ∀ p1 p2 : Poly K, polyEquiv (iso.toFun p1) (iso.toFun p2) → polyEquiv p1 p2 := by
    intro p1 p2 h
    exact polyEquiv_trans (polyEquiv_symm (iso.left_inv p1))
      (polyEquiv_trans (iso.inv_equiv _ _ h) (iso.left_inv p2))
  have hu_ne : ¬ polyEquiv u [] := by
    intro hu0
    have h0 : polyEquiv uC [] :=
      polyEquiv_trans (polyEquiv_symm htu)
        (polyEquiv_trans (iso.map_equiv u [] hu0) iso.map_zero)
    have h2 : polyCoeff uC 2 = 0 := h0 2
    have h2' : polyCoeff uC 2 = 1 := by
      simp [uC, polyX, polyMul, polyAdd, polySmul, polyCoeff]
    exact one_ne_zero (h2'.symm.trans h2)
  have hu3_eq_v2 : polyEquiv (polyMul u (polyMul u u)) (polyMul v v) := by
    apply hinj
    have hlhs : polyEquiv (iso.toFun (polyMul u (polyMul u u))) (polyMul uC (polyMul uC uC)) :=
      polyEquiv_trans (iso.map_mul u (polyMul u u))
        (polyEquiv_mul htu (polyEquiv_trans (iso.map_mul u u) (polyEquiv_mul htu htu)))
    have hrhs : polyEquiv (iso.toFun (polyMul v v)) (polyMul vC vC) :=
      polyEquiv_trans (iso.map_mul v v) (polyEquiv_mul htv htv)
    have hcusp : polyEquiv (polyMul uC (polyMul uC uC)) (polyMul vC vC) :=
      polyEquiv_trans (polyMul_assoc (polyX K) (polyX K) (polyMul uC uC))
        (polyEquiv_trans (polyEquiv_mul_right (polyX K)
          (polyEquiv_trans (polyEquiv_symm (polyMul_assoc (polyX K) uC uC))
            (polyEquiv_trans (polyEquiv_mul_left (polyMul_comm (polyX K) uC) uC)
              (polyMul_assoc uC (polyX K) uC))))
          (polyEquiv_symm (polyMul_assoc (polyX K) uC (polyMul (polyX K) uC))))
    exact polyEquiv_trans hlhs (polyEquiv_trans hcusp (polyEquiv_symm hrhs))
  obtain ⟨w, hw2, _⟩ := poly_cube_eq_sq_exists_root hu_ne hu3_eq_v2
  let wC : Poly K := iso.toFun w
  have hwC_mem : InCuspRing wC := iso.to_mem w
  have hwC_sq : polyEquiv (polyMul wC wC) uC :=
    polyEquiv_trans (polyEquiv_symm (iso.map_mul w w))
      (polyEquiv_trans (iso.map_equiv _ _ hw2) htu)
  have hdiff : polyEquiv (polyMul (polySub wC (polyX K)) (polyAdd wC (polyX K))) [] := by
    have hfac : polyEquiv (polyMul (polySub wC (polyX K)) (polyAdd wC (polyX K)))
        (polySub (polyMul wC wC) uC) := by
      intro i
      rw [polyMul_sub_left wC (polyX K) (polyAdd wC (polyX K)) i, polyCoeff_sub,
        polyMul_add_right wC wC (polyX K) i, polyMul_add_right (polyX K) wC (polyX K) i,
        polyCoeff_add, polyCoeff_add, polyMul_comm (polyX K) wC i, polyCoeff_sub]
      let A := polyCoeff (polyMul wC wC) i
      let B := polyCoeff (polyMul wC (polyX K)) i
      let C := polyCoeff uC i
      show (A + B) - (B + C) = A - C
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc, ← add_assoc B (-B),
        add_neg_cancel, zero_add]
    exact polyEquiv_trans hfac
      (polyEquiv_trans (polyEquiv_sub hwC_sq (polyEquiv_refl uC)) (polySub_self uC))
  rcases polyMul_eq_zero hdiff with h1 | h2
  · have hEq := polyEquiv_of_sub_zero h1 1
    have hw1 : polyCoeff wC 1 = 0 := hwC_mem
    rw [hw1] at hEq
    exact zero_ne_one hEq
  · have hEq := h2 1
    rw [polyCoeff_add, polyCoeff] at hEq
    have hw1 : polyCoeff wC 1 = 0 := hwC_mem
    rw [hw1, zero_add] at hEq
    exact one_ne_zero hEq

-- ============================================================================
-- Section 4: Part 2 — Kovács's Curve Counterexample
-- ============================================================================

private theorem part2 (K : Type) [Field K] [DecidableEq K] :
    (∀ τ : K, pX (curveW τ) = curveX τ ∧ pY (curveW τ) = curveY τ) ∧
    (∀ τ : K, τ ≠ 0 → flopXY (curveX τ) = curveY τ) ∧
    (∀ τ1 τ2 : K, fX (curveX τ1) = fX (curveX τ2) → τ1 = τ2) ∧
    (∀ τ1 τ2 : K, gY (curveY τ1) = gY (curveY τ2) → τ1 = τ2) ∧
    (InCuspRing ([] : Poly K) ∧ InCuspRing (polyConst (1 : K)) ∧
      (∀ p q : Poly K, InCuspRing p → InCuspRing q → InCuspRing (polyAdd p q) ∧ InCuspRing (polyMul p q)) ∧
      ¬ InCuspRing (polyX K) ∧ InCuspRing (polyMul (polyX K) (polyX K)) ∧
      ¬ Nonempty (RingIsoToCusp K)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    simp [pX, pY, curveW, curveX, curveY]
  · intro τ _
    simp [flopXY, curveX, curveY]
  · intro τ1 τ2 hEq
    simp only [fX, curveX, Prod.mk.injEq] at hEq
    rcases hEq with ⟨hsq, _, hcube, _⟩
    by_cases h0 : τ1 = 0
    · subst h0
      rw [zero_mul] at hsq
      rcases mul_eq_zero.mp hsq.symm with h | h <;> exact h.symm
    · have hsq_ne : τ1 * τ1 ≠ 0 := mul_ne_zero h0 h0
      rw [← hsq] at hcube
      exact mul_left_cancel₀ hsq_ne hcube
  · intro τ1 τ2 hEq
    simp only [gY, curveY, Prod.mk.injEq] at hEq
    rcases hEq with ⟨hsq, _, hcube, _⟩
    by_cases h0 : τ1 = 0
    · subst h0
      rw [zero_mul] at hsq
      rcases mul_eq_zero.mp hsq.symm with h | h <;> exact h.symm
    · have hsq_ne : τ1 * τ1 ≠ 0 := mul_ne_zero h0 h0
      rw [← hsq] at hcube
      exact mul_left_cancel₀ hsq_ne hcube
  · refine ⟨rfl, rfl, ?_, ?_, ?_, no_ring_iso_to_cusp K⟩
    · intro p q hp hq
      constructor
      · show polyCoeff (polyAdd p q) 1 = 0
        rw [polyCoeff_add, hp, hq, add_zero]
      · show polyCoeff (polyMul p q) 1 = 0
        rw [polyCoeff_mul_one, hp, hq, mul_zero, zero_mul, add_zero]
    · intro hx
      exact one_ne_zero hx
    · show polyCoeff (polyMul (polyX K) (polyX K)) 1 = 0
      rw [polyCoeff_mul_one]
      simp [polyX, polyCoeff]

-- ============================================================================
-- Section 5: Part 3 — Kovács's Smooth Surface Counterexample
-- ============================================================================

private theorem poly2MulX_coeff_zero {K : Type} [Field K] (P : Poly2 K) (j : Nat) :
    polyCoeff ((poly2MulX P).getD j []) 0 = 0 := by
  induction P generalizing j with
  | nil => simp [poly2MulX, polyCoeff]
  | cons p ps ih =>
    cases j with
    | zero => simp [poly2MulX, polyCoeff]
    | succ j => exact ih j

private theorem part3 (K : Type) [Field K] :
    (∀ x1 w1 x2 w2 : K, fX (x1, 0, w1) = fX (x2, 0, w2) → x1 = x2 ∧ w1 = w2) ∧
    (∀ x w : K, x ≠ 0 → flopXY (x, 0, w) = (x, 0, w * x⁻¹)) ∧
    (∀ x t : K, x ≠ 0 → flopYX (x, 0, t) = (x, 0, x * t)) ∧
    (gY ((0 : K), 0, 0) = gY (0, 0, 1) ∧ ((0 : K), (0 : K), (0 : K)) ≠ (0, 0, 1)) ∧
    (¬ ∃ P : Poly2 K, poly2Equiv (poly2MulX P) (poly2W K)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x1 w1 x2 w2 hEq
    simp only [fX, Prod.mk.injEq] at hEq
    exact ⟨hEq.1, hEq.2.2.2⟩
  · intro x w _
    simp [flopXY]
  · intro x t _
    simp [flopYX]
  · refine ⟨by simp [gY], ?_⟩
    intro h
    simp only [Prod.mk.injEq] at h
    exact zero_ne_one h.2.2
  · rintro ⟨P, hP⟩
    have h10 := hP 1 0
    rw [poly2MulX_coeff_zero P 1] at h10
    exact zero_ne_one h10

-- ============================================================================
-- Section 6: Part 4 — Positive Normalization Uniqueness Criterion
-- ============================================================================

private theorem part4 (L : Type) [Field L] (A AX AY : SubringOfField L)
    (hAX : ∀ a, A.mem a → AX.mem a)
    (hAY : ∀ a, A.mem a → AY.mem a)
    (hXint : ∀ x, AX.mem x → IsIntegralOver A x)
    (hYint : ∀ y, AY.mem y → IsIntegralOver A y)
    (hXnorm : IsIntegrallyClosed AX)
    (hYnorm : IsIntegrallyClosed AY) :
    ∀ x : L, AX.mem x ↔ AY.mem x := by
  intro x
  constructor
  · intro hx
    obtain ⟨p, hp, hmonic, hcoeffs, heval⟩ := hXint x hx
    exact hYnorm x ⟨p, hp, hmonic, fun i => hAY _ (hcoeffs i), heval⟩
  · intro hy
    obtain ⟨p, hp, hmonic, hcoeffs, heval⟩ := hYint x hy
    exact hXnorm x ⟨p, hp, hmonic, fun i => hAX _ (hcoeffs i), heval⟩

end OMA.P_mo_394892

-- ============================================================================
-- Final Solution
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_394892.main :=
  ⟨OMA.P_mo_394892.part1, OMA.P_mo_394892.part2, OMA.P_mo_394892.part3, OMA.P_mo_394892.part4⟩
