-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Signed intervals for the finite Fourier grid

These operations certify the directed integer rounding in the retained
Fourier terms and in the sample weights of the 234446.a1 quadrature.
Multiplication uses all four endpoint products, because the Fourier sum
can have either sign. The Horner recurrence evaluates the prefix, and
multiplication by a rational weight preserves its enclosure.

The preceding geometric-tail certificate supplies the allowance for the
terms omitted from the prefix.
-/

open scoped BigOperators

namespace LeftToSolve.BSD

/-- Integer endpoints in units of the reciprocal of the common scale. -/
structure GridInterval where
  lower : ℤ
  upper : ℤ
deriving Repr

/-- The endpoints enclose the scaled value. -/
def GridInterval.Encloses (b : GridInterval) (scale : ℤ) (x : ℝ) : Prop :=
  (b.lower : ℝ) ≤ (scale : ℝ) * x ∧ (scale : ℝ) * x ≤ (b.upper : ℝ)

private def ceiling (num den : ℤ) : ℤ := -((-num) / den)

private theorem floor_le_div {den : ℤ} (h : 0 < den) (num : ℤ) :
    ((num / den : ℤ) : ℝ) ≤ (num : ℝ) / (den : ℝ) :=
  (le_div_iff₀ (by exact_mod_cast h)).mpr (by exact_mod_cast Int.ediv_mul_le num h.ne')

private theorem div_le_ceiling {den : ℤ} (h : 0 < den) (num : ℤ) :
    (num : ℝ) / (den : ℝ) ≤ (ceiling num den : ℝ) := by
  have k := floor_le_div h (-num)
  unfold ceiling
  push_cast at k ⊢
  rw [neg_div] at k
  linarith

private theorem endpoints_mul {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) (y : ℝ) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  by_cases h : 0 ≤ y
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha h),
      (mul_le_mul_of_nonneg_right hb h).trans (le_max_right _ _)⟩
  · have hn := (le_of_not_ge h)
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb hn),
      (mul_le_mul_of_nonpos_right ha hn).trans (le_max_left _ _)⟩

private theorem four_corners {a b c d x y : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have aBounds : min (a * c) (a * d) ≤ a * y ∧ a * y ≤ max (a * c) (a * d) := by
    simpa only [mul_comm a] using endpoints_mul hc hd a
  have bBounds : min (b * c) (b * d) ≤ b * y ∧ b * y ≤ max (b * c) (b * d) := by
    simpa only [mul_comm b] using endpoints_mul hc hd b
  have xBounds := endpoints_mul ha hb y
  exact ⟨(min_le_min aBounds.1 bBounds.1).trans xBounds.1,
    xBounds.2.trans (max_le_max aBounds.2 bBounds.2)⟩

/-- Directed integer multiplication of two possibly signed intervals. -/
def GridInterval.mul (scale : ℤ) (a b : GridInterval) : GridInterval :=
  let ll := a.lower * b.lower
  let lu := a.lower * b.upper
  let ul := a.upper * b.lower
  let uu := a.upper * b.upper
  ⟨min (min ll lu) (min ul uu) / scale, ceiling (max (max ll lu) (max ul uu)) scale⟩

theorem GridInterval.encloses_mul {scale : ℤ} (hs : 0 < scale)
    {a b : GridInterval} {x y : ℝ} (hx : a.Encloses scale x) (hy : b.Encloses scale y) :
    (GridInterval.mul scale a b).Encloses scale (x * y) := by
  have hs' : 0 < (scale : ℝ) := by exact_mod_cast hs
  have corners := four_corners hx.1 hx.2 hy.1 hy.2
  have value : (scale : ℝ) * (x * y) =
      ((scale : ℝ) * x) * ((scale : ℝ) * y) / (scale : ℝ) := by field_simp
  unfold GridInterval.Encloses GridInterval.mul
  dsimp only
  rw [value]
  constructor
  · refine (floor_le_div hs _).trans (div_le_div_of_nonneg_right ?_ hs'.le)
    simpa only [Int.cast_min, Int.cast_mul] using corners.1
  · refine (div_le_div_of_nonneg_right ?_ hs'.le).trans (div_le_ceiling hs _)
    simpa only [Int.cast_max, Int.cast_mul] using corners.2

/-- Apply a nonnegative rational weight using directed rounding. -/
def GridInterval.weight (num den : ℤ) (b : GridInterval) : GridInterval :=
  ⟨b.lower * num / den, ceiling (b.upper * num) den⟩

theorem GridInterval.encloses_weight {scale num den : ℤ} {b : GridInterval} {x : ℝ}
    (hn : 0 ≤ num) (hd : 0 < den) (hx : b.Encloses scale x) :
    (b.weight num den).Encloses scale (x * ((num : ℝ) / den)) := by
  have hn' : 0 ≤ (num : ℝ) := by exact_mod_cast hn
  have hd' : 0 ≤ (den : ℝ) := by exact_mod_cast hd.le
  unfold GridInterval.Encloses GridInterval.weight
  dsimp only
  rw [show (scale : ℝ) * (x * ((num : ℝ) / (den : ℝ))) =
    (scale : ℝ) * x * (num : ℝ) / (den : ℝ) by ring]
  constructor
  · refine (floor_le_div hd _).trans (div_le_div_of_nonneg_right ?_ hd')
    simpa only [Int.cast_mul] using mul_le_mul_of_nonneg_right hx.1 hn'
  · refine (div_le_div_of_nonneg_right ?_ hd').trans (div_le_ceiling hd _)
    simpa only [Int.cast_mul] using mul_le_mul_of_nonneg_right hx.2 hn'

private def roundedHornerPrefix (scale : ℤ) (q : GridInterval) (a : ℕ → ℤ) :
    ℕ → ℕ → GridInterval
  | _, 0 => ⟨0, 0⟩
  | start, n + 1 =>
    let tail := GridInterval.mul scale q (roundedHornerPrefix scale q a (start + 1) n)
    ⟨scale * a start + tail.lower, scale * a start + tail.upper⟩

private theorem prefix_succ_eq (a : ℕ → ℤ) (start n : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range (n + 1), (a (start + i) : ℝ) * x ^ i) =
    (a start : ℝ) + x * (∑ i ∈ Finset.range n, (a (start + 1 + i) : ℝ) * x ^ i) := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  simp only [Nat.add_zero, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show start + 1 + i = start + (i + 1) by omega, pow_succ]
  ring

private theorem roundedHornerPrefix_sound {scale : ℤ} (hs : 0 < scale)
    {q : GridInterval} {x : ℝ} (hx : q.Encloses scale x) (a : ℕ → ℤ) (start n : ℕ) :
    (roundedHornerPrefix scale q a start n).Encloses scale
      (∑ i ∈ Finset.range n, (a (start + i) : ℝ) * x ^ i) := by
  induction n generalizing start with
  | zero => simp [roundedHornerPrefix, GridInterval.Encloses]
  | succ n ih =>
    have h := GridInterval.encloses_mul hs hx (ih (start + 1))
    rw [prefix_succ_eq]
    unfold roundedHornerPrefix GridInterval.Encloses
    simp only [Int.cast_add, Int.cast_mul, mul_add]
    exact ⟨add_le_add le_rfl h.1, add_le_add le_rfl h.2⟩

/-- Evaluate the first `terms` of the Fourier series, starting at coefficient one. -/
def roundedFourierPrefix (scale : ℤ) (q : GridInterval) (a : ℕ → ℤ) (terms : ℕ) : GridInterval :=
  GridInterval.mul scale q (roundedHornerPrefix scale q a 1 terms)

theorem roundedFourierPrefix_sound {scale : ℤ} (hs : 0 < scale)
    {q : GridInterval} {x : ℝ} (hx : q.Encloses scale x) (a : ℕ → ℤ) (terms : ℕ) :
    (roundedFourierPrefix scale q a terms).Encloses scale
      (∑ n ∈ Finset.range terms, (a (n + 1) : ℝ) * x ^ (n + 1)) := by
  have hr := GridInterval.encloses_mul hs hx (roundedHornerPrefix_sound hs hx a 1 terms)
  have eq :
      x * (∑ n ∈ Finset.range terms, (a (1 + n) : ℝ) * x ^ n) =
        ∑ n ∈ Finset.range terms, (a (n + 1) : ℝ) * x ^ (n + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [add_comm 1 n, pow_succ]
    ring
  rwa [eq] at hr

/-- Widen a Fourier enclosure by an absolute scaled tail allowance. -/
def GridInterval.widen (b : GridInterval) (allowance : ℤ) : GridInterval :=
  ⟨b.lower - allowance, b.upper + allowance⟩

theorem GridInterval.encloses_widen {scale allowance : ℤ} {b : GridInterval} {value exactValue : ℝ}
    (h : b.Encloses scale value) (ht : (scale : ℝ) * |exactValue - value| ≤ (allowance : ℝ))
    (hs : 0 ≤ scale) :
    (b.widen allowance).Encloses scale exactValue := by
  have hs' : 0 ≤ (scale : ℝ) := by exact_mod_cast hs
  have upper := (mul_le_mul_of_nonneg_left (le_abs_self (exactValue - value)) hs').trans ht
  have lower := (mul_le_mul_of_nonneg_left (neg_le_abs (exactValue - value)) hs').trans ht
  unfold GridInterval.widen GridInterval.Encloses
  push_cast
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Add enclosures for all retained grid sites. -/
def GridInterval.sum {ι : Type*} (sites : Finset ι) (bounds : ι → GridInterval) : GridInterval :=
  ⟨∑ i ∈ sites, (bounds i).lower, ∑ i ∈ sites, (bounds i).upper⟩

theorem GridInterval.encloses_sum {scale : ℤ} {ι : Type*} (sites : Finset ι)
    {bounds : ι → GridInterval} {values : ι → ℝ}
    (proofs : ∀ i ∈ sites, (bounds i).Encloses scale (values i)) :
    (GridInterval.sum sites bounds).Encloses scale (∑ i ∈ sites, values i) := by
  simp only [GridInterval.sum, GridInterval.Encloses, Int.cast_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i hi ↦ (proofs i hi).1),
    Finset.sum_le_sum (fun i hi ↦ (proofs i hi).2)⟩

end LeftToSolve.BSD
