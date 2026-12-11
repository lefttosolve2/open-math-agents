-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-!
# Directed intervals for the normalization of 234446.a1

The quadrature normalizes the Fourier argument by `2π / sqrt(234446)`.
Machin's formula and even arctangent truncations give rational endpoints
for π. An integer square root bounds the denominator. The intermediate
rounding matches `pi_bounds` and the conductor normalization in
`complex_second_234446.py`.
-/

open Finset
open scoped BigOperators Interval

namespace LeftToSolve.BSD

private noncomputable def atanPartial (x : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / (2 * (j : ℝ) + 1)

private theorem atan_integral (x : ℝ) :
    (∫ t in (0 : ℝ)..x, 1 / (1 + t ^ 2)) = Real.arctan x := by
  have continuousInv : Continuous (fun t : ℝ ↦ 1 / (1 + t ^ 2)) := by
    apply continuous_const.div (by fun_prop)
    intro t
    positivity
  simpa only [Real.arctan_zero, sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ Real.hasDerivAt_arctan t) (continuousInv.intervalIntegrable 0 x)

private theorem geometric_finite (t : ℝ) (n : ℕ) :
    (∑ j ∈ range n, (-1 : ℝ) ^ j * t ^ (2 * j)) * (1 + t ^ 2) =
      1 - (-t ^ 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih, pow_succ, pow_mul, ← mul_pow, neg_one_mul]
    ring

private theorem atanEven_bound {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    atanPartial x (2 * k) ≤ Real.arctan x ∧
      Real.arctan x ≤ atanPartial x (2 * k) + x ^ (2 * (2 * k) + 1) / (2 * (2 * k : ℝ) + 1) := by
  let p (t : ℝ) := ∑ j ∈ range (2 * k), (-1 : ℝ) ^ j * t ^ (2 * j)
  let rest (t : ℝ) := t ^ (2 * (2 * k))
  let a (t : ℝ) := 1 / (1 + t ^ 2)
  have expansion (t : ℝ) : a t - p t = rest t / (1 + t ^ 2) := by
    have tailEq : (-t ^ 2) ^ (2 * k) = rest t := by
      rw [pow_mul, neg_sq]
      dsimp [rest]
      rw [pow_mul, pow_mul]
    have geo := geometric_finite t (2 * k)
    rw [tailEq] at geo
    have positive : 0 < 1 + t ^ 2 := by positivity
    change p t * (1 + t ^ 2) = _ at geo
    dsimp only [a]
    field_simp
    linarith
  have ip : IntervalIntegrable p MeasureTheory.volume 0 x :=
    (continuous_finsetSum (range (2 * k)) fun j _ ↦
      continuous_const.mul (continuous_pow (2 * j))).intervalIntegrable 0 x
  have ir : IntervalIntegrable rest MeasureTheory.volume 0 x :=
    (continuous_pow _).intervalIntegrable 0 x
  have ia : IntervalIntegrable a MeasureTheory.volume 0 x := by
    apply Continuous.intervalIntegrable
    apply continuous_const.div (by fun_prop)
    intro t
    positivity
  have lower : (∫ t in (0 : ℝ)..x, p t) ≤ ∫ t in (0 : ℝ)..x, a t := by
    apply intervalIntegral.integral_mono_on hx ip ia
    intro t ht
    have nonneg : 0 ≤ rest t / (1 + t ^ 2) := by
      apply div_nonneg (pow_nonneg ht.1 _)
      positivity
    linarith [expansion t]
  have upper : (∫ t in (0 : ℝ)..x, a t) ≤ (∫ t in (0 : ℝ)..x, p t) + ∫ t in (0 : ℝ)..x, rest t := by
    rw [← intervalIntegral.integral_add ip ir]
    apply intervalIntegral.integral_mono_on hx ia (ip.add ir)
    intro t ht
    have division : rest t / (1 + t ^ 2) ≤ rest t := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)).mpr
      exact le_mul_of_one_le_right (pow_nonneg ht.1 _) (le_add_of_nonneg_right (sq_nonneg t))
    linarith [expansion t]
  have integrateP : (∫ t in (0 : ℝ)..x, p t) = atanPartial x (2 * k) := by
    unfold p atanPartial
    rw [intervalIntegral.integral_finsetSum (s := range (2 * k))
      (f := fun j t ↦ (-1 : ℝ) ^ j * t ^ (2 * j)) fun j _ ↦
        (continuous_const.mul (continuous_pow (2 * j))).intervalIntegrable 0 x]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    norm_num
    ring
  have integrateR : (∫ t in (0 : ℝ)..x, rest t) =
      x ^ (2 * (2 * k) + 1) / (2 * (2 * k : ℝ) + 1) := by
    unfold rest
    rw [integral_pow]
    push_cast
    norm_num
  change (∫ t in (0 : ℝ)..x, p t) ≤ (∫ t in (0 : ℝ)..x, 1 / (1 + t ^ 2)) at lower
  change (∫ t in (0 : ℝ)..x, 1 / (1 + t ^ 2)) ≤ _ at upper
  rw [atan_integral, integrateP] at lower
  rw [atan_integral, integrateP, integrateR] at upper
  exact ⟨lower, upper⟩

private def atanRat (x : ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ range n, (-1 : ℚ) ^ j * x ^ (2 * j + 1) / (2 * (j : ℚ) + 1)

private theorem atanRat_cast (x : ℚ) (n : ℕ) : (atanRat x n : ℝ) = atanPartial (x : ℝ) n := by
  simp [atanRat, atanPartial]

private def piLower : ℚ := 16 * atanRat (1 / 5) 180 -
  4 * (atanRat (1 / 239) 56 + (1 / 239 : ℚ) ^ 113 / 113)

private def piUpper : ℚ := 16 * (atanRat (1 / 5) 180 + (1 / 5 : ℚ) ^ 361 / 361) -
  4 * atanRat (1 / 239) 56

set_option exponentiation.threshold 512 in
private theorem piRational_bounds : (piLower : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piUpper : ℝ) := by
  have a := atanEven_bound (x := 1 / 5) (by norm_num) 90
  have b := atanEven_bound (x := 1 / 239) (by norm_num) 28
  have machin := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  simp only [← one_div] at machin
  norm_num at a b
  push_cast [piLower, piUpper]
  rw [atanRat_cast, atanRat_cast]
  norm_num
  exact ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩

/-- Rounding Machin's rational bounds gives an integer enclosure for scaled π. -/
def roundedPi (scale : ℕ) : ℤ × ℤ :=
  (⌊(scale : ℚ) * piLower⌋, ⌈(scale : ℚ) * piUpper⌉)

theorem roundedPi_sound (scale : ℕ) :
    ((roundedPi scale).1 : ℝ) ≤ (scale : ℝ) * Real.pi ∧
      (scale : ℝ) * Real.pi ≤ ((roundedPi scale).2 : ℝ) := by
  have lo := (Int.floor_le ((↑((scale : ℚ) * piLower) : ℝ)))
  have hi := (Int.le_ceil ((↑((scale : ℚ) * piUpper) : ℝ)))
  rw [Rat.floor_cast] at lo
  rw [Rat.ceil_cast] at hi
  constructor
  · apply le_trans ?_ (mul_le_mul_of_nonneg_left piRational_bounds.1 (Nat.cast_nonneg _))
    simpa only [roundedPi, Rat.cast_mul, Rat.cast_natCast] using lo
  · apply (mul_le_mul_of_nonneg_left piRational_bounds.2 (Nat.cast_nonneg _)).trans
    simpa only [roundedPi, Rat.cast_mul, Rat.cast_natCast] using hi

/-- The lower integer endpoint of the square root of the scaled conductor. -/
def roundedSqrt (scale n : ℕ) : ℕ := Nat.sqrt (n * scale ^ 2)

theorem roundedSqrt_sound (scale n : ℕ) :
    (roundedSqrt scale n : ℝ) ≤ (scale : ℝ) * Real.sqrt n ∧
      (scale : ℝ) * Real.sqrt n ≤ (roundedSqrt scale n : ℝ) + 1 := by
  let arg := n * scale ^ 2
  have arg0 : 0 ≤ (arg : ℝ) := Nat.cast_nonneg _
  have sqrtEq : (scale : ℝ) * Real.sqrt n = Real.sqrt arg := by
    dsimp [arg]
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (Nat.cast_nonneg scale), mul_comm]
  have low : (roundedSqrt scale n : ℕ) ^ 2 ≤ arg := (Nat.le_sqrt'.mp le_rfl)
  have high : arg < (roundedSqrt scale n + 1 : ℕ) ^ 2 :=
    (Nat.sqrt_lt'.mp (Nat.lt_succ_self (Nat.sqrt arg)))
  rw [sqrtEq]
  constructor
  · exact (Real.le_sqrt (Nat.cast_nonneg _) arg0).mpr (by exact_mod_cast low)
  · exact (Real.sqrt_le_left (by positivity)).mpr (by exact_mod_cast high.le)

private theorem intFloor_le {d : ℤ} (hd : 0 < d) (a : ℤ) :
    ((a / d : ℤ) : ℝ) ≤ ((a : ℝ) / (d : ℝ)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  exact (le_div_iff₀ hd').mpr (by exact_mod_cast Int.ediv_mul_le a hd.ne')

private theorem le_intCeil {d : ℤ} (hd : 0 < d) (a : ℤ) :
    (a : ℝ) / (d : ℝ) ≤ ((-((-a) / d) : ℤ) : ℝ) := by
  have r := intFloor_le hd (-a)
  push_cast at r ⊢
  rw [neg_div] at r
  linarith

/-- The directed integer endpoints for the scaled Fourier normalization of 234446.a1. -/
def roundedAlpha234446 (scale : ℕ) : ℤ × ℤ :=
  let pi := roundedPi scale
  let root : ℤ := roundedSqrt scale 234446
  (2 * (scale : ℤ) * pi.1 / (root + 1), -((-(2 * (scale : ℤ) * pi.2)) / root))

theorem roundedAlpha234446_sound {scale : ℕ} (hs : 0 < scale) :
    let α := 2 * Real.pi / Real.sqrt 234446
    ((roundedAlpha234446 scale).1 : ℝ) ≤ (scale : ℝ) * α ∧
      (scale : ℝ) * α ≤ ((roundedAlpha234446 scale).2 : ℝ) := by
  let r : ℕ := roundedSqrt scale 234446
  let p := roundedPi scale
  let denom : ℝ := (scale : ℝ) * Real.sqrt 234446
  have r0 : 0 < r := by
    have h : 1 ≤ 234446 * scale ^ 2 := Nat.succ_le_of_lt (by positivity)
    exact Nat.le_sqrt'.mpr (by simpa using h)
  have r0' : 0 < (r : ℝ) := by exact_mod_cast r0
  have r0z : 0 < (r : ℤ) := by exact_mod_cast r0
  have s0' : 0 < (scale : ℝ) := by exact_mod_cast hs
  have d0 : 0 < denom := by dsimp [denom]; positivity
  have g := roundedSqrt_sound scale 234446
  have rLow : (r : ℝ) ≤ denom := g.1
  have rHigh : denom ≤ (r : ℝ) + 1 := g.2
  have pp := roundedPi_sound scale
  have hs2 : 0 ≤ (2 * (scale : ℝ)) := by positivity
  have numeratorNonneg : 0 ≤ 2 * (scale : ℝ) * ((scale : ℝ) * Real.pi) := by positivity
  have value : (scale : ℝ) * (2 * Real.pi / Real.sqrt 234446) =
      2 * (scale : ℝ) * ((scale : ℝ) * Real.pi) / denom := by
    unfold denom
    field_simp
  dsimp only [roundedAlpha234446]
  change (((2 * (scale : ℤ) * p.1 / ((r : ℤ) + 1) : ℤ)) : ℝ) ≤ _ ∧
    _ ≤ ((-((-(2 * (scale : ℤ) * p.2)) / (r : ℤ)) : ℤ) : ℝ)
  rw [value]
  constructor
  · refine (intFloor_le (by positivity : 0 < (r : ℤ) + 1) _).trans ?_
    push_cast
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left pp.1 hs2) (by positivity)).trans
      (div_le_div_of_nonneg_left numeratorNonneg d0 rHigh)
  · refine (div_le_div_of_nonneg_left numeratorNonneg r0' rLow).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left pp.2 hs2) r0'.le).trans ?_
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
      le_intCeil r0z (2 * (scale : ℤ) * p.2)

end LeftToSolve.BSD
