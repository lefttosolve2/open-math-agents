import OMAStatements.S_mo_356238
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# A centered fractional-part sum for unimodular circle discrepancy

Write A = a² + c² and B = ab + cd. Multiplication of the defining
inequality by A gives the exact normal form (Ax + By)² + y² ≤ AX.
On adding the counts over the integer rows, the two floor errors are
equal by symmetry. Their common phase has linear coefficient B/A,
which can be reduced modulo 1.

The remaining nonoscillating semicircle sum has error O(X^(1/4)),
with no epsilon loss, by an elementary comparison with successive chords.
-/

namespace OMA.R_mo_356238_R1

open OMA.S_mo_356238 Finset Real

/-- Square-root cancellation for a single centered fractional-part sum. -/
def H1 : Prop :=
  ∀ α β : ℝ, 0 < α → 0 ≤ β → β < 1 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      |∑ j ∈ Icc (-(⌊R⌋₊:ℤ)) (⌊R⌋₊:ℤ),
        (Int.fract (α * √(R^2 - (j:ℝ)^2) + β * j) - 1/2)| ≤ C * R^(1/2 + ε)

/-- Quadrature for the semicircle up to its square-root singularity. -/
def H2 : Prop :=
  ∀ R : ℝ, 1 ≤ R →
    |R + 2 * (∑ i ∈ range ⌊R⌋₊, √(R^2 - ((i:ℝ)+1)^2)) - π * R^2/2| ≤ 4 * √R

section Rows


private noncomputable def U (A B R : ℝ) (j : ℤ) :=
  (√(R^2 - (j:ℝ)^2) + B*j)/A

private noncomputable def rows (R : ℝ) := Icc (-(⌊R⌋₊:ℤ)) (⌊R⌋₊:ℤ)

private noncomputable def row (A B R : ℝ) (j : ℤ) : Finset (ℤ × ℤ) :=
  Icc (-⌊U A B R j⌋) ⌊U A B R (-j)⌋ ×ˢ {j}

private theorem mem_rows {R : ℝ} (hr : 0 ≤ R) (j : ℤ) :
    j ∈ rows R ↔ |(j:ℝ)| ≤ R := by
  rw [rows, mem_Icc, Int.natCast_floor_eq_floor hr, neg_le, Int.le_floor,
    Int.le_floor, Int.cast_neg, abs_le, neg_le]

private theorem mem_row {A B R : ℝ} (ha : 0 < A) (hr : 0 ≤ R) (i j : ℤ) :
    j ∈ rows R ∧ (i,j) ∈ row A B R j ↔ (A*i+B*j)^2 + (j:ℝ)^2 ≤ R^2 := by
  rw [mem_rows hr, row, mem_product, mem_singleton, eq_self, and_true, mem_Icc,
    neg_le, Int.le_floor, Int.le_floor, Int.cast_neg, U, U,
    Int.cast_neg, neg_sq, le_div_iff₀ ha, le_div_iff₀ ha]
  have hs := Real.sqrt_nonneg (R^2 - (j:ℝ)^2)
  constructor
  · rintro ⟨hj,hi,hk⟩
    have hj2 := pow_le_pow_left₀ (abs_nonneg _) hj 2
    rw [sq_abs] at hj2
    have he := Real.sq_sqrt (sub_nonneg.mpr hj2)
    have hlo : -√(R^2 - (j:ℝ)^2) ≤ A*i+B*j := by linarith
    have hu : A*i+B*j ≤ √(R^2 - (j:ℝ)^2) := by linarith
    have H := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hlo,hu⟩) 2
    rw [sq_abs] at H
    linarith
  · intro h
    have hj2 : (j:ℝ)^2 ≤ R^2 := by nlinarith [sq_nonneg (A*i+B*j)]
    have hj : |(j:ℝ)| ≤ R := by nlinarith [sq_abs (j:ℝ)]
    have he := Real.sq_sqrt (sub_nonneg.mpr hj2)
    have hu : |A*i+B*j| ≤ √(R^2 - (j:ℝ)^2) := by nlinarith [sq_abs (A*i+B*j)]
    obtain ⟨hl,hh⟩ := abs_le.mp hu
    exact ⟨hj,by linarith,by linarith⟩

private theorem row_count {A B R : ℝ} (ha : 0 < A) (j : ℤ) :
    ((row A B R j).card:ℝ) =
      (⌊U A B R j⌋:ℝ) + (⌊U A B R (-j)⌋:ℝ) + 1 := by
  have hs : 0 ≤ U A B R j + U A B R (-j) := by
    rw [U,U,Int.cast_neg,neg_sq,← add_div]
    exact div_nonneg (by linarith [Real.sqrt_nonneg (R^2 - (j:ℝ)^2)]) ha.le
  have h : -⌊U A B R j⌋ ≤ ⌊U A B R (-j)⌋ + 1 := by
    have H : (-⌊U A B R j⌋:ℝ) < ⌊U A B R (-j)⌋ + 2 := by
      linarith [Int.lt_floor_add_one (U A B R j), Int.lt_floor_add_one (U A B R (-j))]
    have h' : -⌊U A B R j⌋ < ⌊U A B R (-j)⌋ + 2 := by exact_mod_cast H
    omega
  rw [row, card_product, card_singleton, mul_one, ← Int.cast_natCast,
    Int.card_Icc_of_le _ _ h]
  push_cast
  ring


private theorem split (f : ℤ → ℝ) (n : ℕ) :
    ∑ j ∈ Icc (-(n:ℤ)) (n:ℤ), f j =
      f 0 + ∑ i ∈ range n, (f ((i:ℤ)+1) + f (-((i:ℤ)+1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Icc (-((n:ℤ)+1)) ((n:ℤ)+1) =
        insert ((n:ℤ)+1) (insert (-((n:ℤ)+1)) (Icc (-(n:ℤ)) (n:ℤ))) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    push_cast
    rw [h, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ]
    ring

private theorem reflect (f : ℤ → ℝ) (R : ℝ) :
    ∑ j ∈ rows R, f (-j) = ∑ j ∈ rows R, f j := by
  rw [rows, split, split]
  simp only [neg_zero, neg_neg]
  exact congrArg (f 0 + ·) (sum_congr rfl fun _ _ => add_comm _ _)

private theorem disjoint_rows (A B R : ℝ) :
    (↑(rows R) : Set ℤ).PairwiseDisjoint (row A B R) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro z hi hj
  simp only [row, mem_product, mem_singleton] at hi hj
  exact hij (hi.2.symm.trans hj.2)

private theorem normalized (a b c d X : ℝ) (hd : |a*d-b*c| = 1) {A B R : ℝ}
    (hA : A = a^2+c^2) (hB : B = a*b+c*d) (hR : R^2 = A*X) (ha : 0 < A) (hr : 0 ≤ R) :
    latticeCount a b c d X = ((rows R).biUnion (row A B R)).card := by
  have hdet : (a*d-b*c)^2 = 1 := by rw [← sq_abs,hd,one_pow]
  unfold latticeCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨i,j⟩
  rw [Set.mem_ofPred_eq, Finset.mem_coe, mem_biUnion]
  have eq : (∃ k ∈ rows R, (i,j) ∈ row A B R k) ↔
      j ∈ rows R ∧ (i,j) ∈ row A B R j := by
    constructor
    · rintro ⟨k,hk,h⟩
      have he : j = k := by simpa only [row,mem_product,mem_singleton] using (mem_product.mp h).2
      subst k
      exact ⟨hk,h⟩
    · exact fun h => ⟨j,h⟩
  rw [eq, mem_row ha hr, hR, ← mul_le_mul_iff_right₀ ha]
  apply iff_of_eq
  congr 1
  rw [hA,hB]
  linear_combination (j:ℝ)^2 * hdet

private noncomputable def phase (α β R : ℝ) :=
  ∑ j ∈ rows R, (Int.fract (α * √(R^2 - (j:ℝ)^2) + β * j) - 1/2)

private noncomputable def semicircle (R : ℝ) :=
  R + 2 * (∑ i ∈ range ⌊R⌋₊, √(R^2 - ((i:ℝ)+1)^2))

private theorem add_pair (A B R : ℝ) (j : ℤ) :
    U A B R j + U A B R (-j) = 2*(1/A) * √(R^2 - (j:ℝ)^2) := by
  rw [U,U,Int.cast_neg,neg_sq]
  ring

private theorem sum_U (A B R : ℝ) (hr : 0 ≤ R) :
    ∑ j ∈ rows R, U A B R j = (1/A)*semicircle R := by
  rw [rows,split,semicircle]
  have hz : U A B R 0 = (1/A)*R := by
    rw [U]
    simp [Real.sqrt_sq hr,div_eq_mul_inv,mul_comm]
  rw [hz]
  simp_rw [add_pair]
  push_cast
  rw [← mul_sum]
  ring

private theorem reduce_shift (A B R : ℝ) (j : ℤ) :
    Int.fract (1/A * √(R^2 - (j:ℝ)^2) + Int.fract (B/A)*j) =
      Int.fract (U A B R j) := by
  rw [show 1/A * √(R^2 - (j:ℝ)^2) + Int.fract (B/A)*j =
        U A B R j - ((⌊B/A⌋*j:ℤ):ℝ) by
      rw [U,Int.fract,Int.cast_mul]; ring, Int.fract_sub_intCast]

private theorem count (A B R : ℝ) (ha : 0 < A) (hr : 0 ≤ R) :
    (((rows R).biUnion (row A B R)).card:ℝ) =
      2*((1/A)*semicircle R - phase (1/A) (Int.fract (B/A)) R) := by
  rw [card_biUnion (disjoint_rows A B R), Nat.cast_sum, ← sum_U A B R hr, phase]
  simp_rw [row_count ha,reduce_shift,Int.fract]
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    reflect (fun j => (⌊U A B R j⌋:ℝ))]
  simp only [sum_const, nsmul_eq_mul]
  ring

end Rows


theorem main : H1 → H2 → type_of% @OMA.S_mo_356238.main := by
  intro h1 h2 a b c d hd ε hε
  let A := a^2+c^2
  let B := a*b+c*d
  have ha : 0 < A := by
    by_contra! h
    have : a = 0 := by unfold A at h; nlinarith [sq_nonneg c]
    have hc : c = 0 := by unfold A at h; nlinarith [sq_nonneg a]
    simp [this,hc] at hd
  have hi : 0 < 1/A := by positivity
  let p := (1:ℝ)/2 + 2*ε
  obtain ⟨C,hC,hS⟩ := h1 (1/A) (Int.fract (B/A)) hi (Int.fract_nonneg _) (Int.fract_lt_one _)
    (2*ε) (by positivity)
  refine ⟨2 * (4*(1/A) + C) * (√A)^p, 1/A, by positivity, ?_⟩
  intro X hX
  have hx : 0 < X := hi.trans_le hX
  let R := √(A*X)
  have hr : 1 ≤ R := Real.one_le_sqrt.mpr (by
    rw [div_le_iff₀ ha,mul_comm] at hX; exact hX)
  have hr0 := zero_le_one.trans hr
  have hr2 : R^2 = A*X := Real.sq_sqrt (by positivity)
  have hpow : R^p = (√A)^p * X^(1/4 + ε) := by
    rw [show R = √A*√X from Real.sqrt_mul ha.le _,Real.mul_rpow (by positivity) (by positivity),
      Real.sqrt_eq_rpow X, ← Real.rpow_mul hx.le, show (1:ℝ)/2*p = 1/4+ε by unfold p;ring]
  have he : π * X = 2*((1/A)*(π * R^2/2)) := by
    rw [hr2]
    field_simp
  have hb : |semicircle R - π * R^2/2| ≤ 4 * R^p :=
    (h2 R hr).trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_eq_rpow R).le.trans (Real.rpow_le_rpow_of_exponent_le hr
        (show 1/2 ≤ p by unfold p;linarith))) (by norm_num))
  have hs : |phase (1/A) (Int.fract (B/A)) R| ≤ C * R^p := hS R hr
  rw [normalized a b c d X hd (A := A) (B := B) rfl rfl hr2 ha hr0, count A B R ha hr0,
      he, mul_assoc (2 * _) _ _, ← hpow]
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  obtain ⟨sl,su⟩ := abs_le.mp hs
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl hi.le,
    mul_le_mul_of_nonneg_left hu hi.le, sl, su]

end OMA.R_mo_356238_R1
