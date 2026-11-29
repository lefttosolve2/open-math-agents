import OMAReductions.R_oeis_a334168_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factorial.Basic

/-!
Rational separation of the logarithm of ten.

The proof uses a rational monomial interpolation matrix, a polynomial zero
estimate, and an analytic interpolation determinant bound. The parameters
are chosen for the stated threshold. All intermediate bounds are included.
-/

noncomputable section

/-!
Explicit parameters for the rational monomial interpolation argument

Every parameter estimate in this file is unconditional. The final theorem is
only the scalar incompatibility of two explicitly stated determinant bounds;
the analytic determinant and arithmetic denominator lemmas are proved elsewhere.
-/


namespace P6_98.Parameters

def scale (n : ℕ) : ℕ := Nat.sqrt n / 100
def polyDegree (k : ℕ) : ℕ := 1000 * k
def frequencyBound (k : ℕ) : ℕ := 2 * k
def nodeBound (k : ℕ) : ℕ := 20 * k
def derivativeBound (k : ℕ) : ℕ := 110 * k
def dimension (k : ℕ) : ℕ := (1000 * k + 1) * (2 * k + 1)

theorem log_two_le_one : Real.log (2 : ℝ) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  exact h

theorem log_two_le_five_sixths : Real.log (2 : ℝ) ≤ 5 / 6 := by
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  have heq : Real.log (2 : ℝ) = Real.log (3 / 2) + Real.log (4 / 3) := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) / 2 ≠ 0)
      (by norm_num : (4 : ℝ) / 3 ≠ 0)]
    norm_num
  linarith

theorem log_ten_lt_three : Real.log (10 : ℝ) < 3 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
  have heq : Real.log (10 : ℝ) = 3 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (10 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (5 / 4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  linarith [log_two_le_five_sixths]

theorem one_lt_log_ten : 1 < Real.log (10 : ℝ) := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 4)
    (by norm_num : (4 : ℝ) < 10)
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h
  norm_num at h
  nlinarith [half_le_log_two]

/-- A tangent bound at a fixed power of two controls every logarithmic cost. -/
theorem log_1008_mul_le {x : ℝ} (hx : 300 ≤ x) :
    Real.log (1008 * x) ≤ x / 8 := by
  have hx0 : 0 < x := by linarith
  have hmono : Real.log (1008 * x) ≤ Real.log (1024 * x) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have ht := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < x / 256 by positivity)
  have heq : Real.log (1024 * x) =
      18 * Real.log 2 + Real.log (x / 256) := by
    rw [show (1024 : ℝ) * x = (2 : ℝ) ^ (18 : ℕ) * (x / 256) by ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  rw [heq] at hmono
  linarith [log_two_le_one]

theorem scale_ge_three_hundred {n : ℕ} (hn : 10 ^ 9 ≤ n) :
    300 ≤ scale n := by
  have hs : 30000 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by norm_num at hn ⊢; omega)
  dsimp [scale]
  omega

theorem scale_sq_le (n : ℕ) : 10000 * scale n ^ 2 ≤ n := by
  have hs : 100 * scale n ≤ Nat.sqrt n := by
    dsimp [scale]
    omega
  calc
    10000 * scale n ^ 2 = (100 * scale n) ^ 2 := by ring
    _ ≤ Nat.sqrt n ^ 2 := Nat.pow_le_pow_left hs 2
    _ ≤ n := Nat.sqrt_le' n

theorem lt_scale_upper_sq {n : ℕ} (hn : 10 ^ 9 ≤ n) :
    n < (101 * scale n) ^ 2 := by
  have hk := scale_ge_three_hundred hn
  have hs : Nat.sqrt n + 1 ≤ 100 * (scale n + 1) := by
    dsimp [scale]
    omega
  have ht : 100 * (scale n + 1) ≤ 101 * scale n := by omega
  exact (Nat.lt_succ_sqrt' n).trans_le
    (Nat.pow_le_pow_left (by simpa only [Nat.succ_eq_add_one] using hs.trans ht) 2)

theorem dimension_pos (k : ℕ) : 0 < dimension k := by
  dsimp [dimension]
  positivity

theorem dimension_lower (k : ℕ) : 2000 * k ^ 2 ≤ dimension k := by
  dsimp [dimension]
  nlinarith

theorem dimension_upper {k : ℕ} (hk : 1 ≤ k) : dimension k ≤ 3003 * k ^ 2 := by
  have h1 : 1000 * k + 1 ≤ 1001 * k := by omega
  have h2 : 2 * k + 1 ≤ 3 * k := by omega
  have h := Nat.mul_le_mul h1 h2
  dsimp [dimension]
  nlinarith only [h]

/-- This is the strict hypothesis of the polynomial zero estimate. -/
theorem multiplicity_condition {k : ℕ} (hk : 300 ≤ k) :
    (polyDegree k + nodeBound k + 1) * (frequencyBound k + 1) <
      (derivativeBound k + 1) * (nodeBound k + 1) := by
  dsimp [polyDegree, nodeBound, frequencyBound, derivativeBound]
  have hh : 300 * k ≤ k ^ 2 := by nlinarith
  nlinarith only [hk, hh]

theorem two_derivativeBound_le_dimension_sub_one (k : ℕ) :
    2 * derivativeBound k ≤ dimension k - 1 := by
  dsimp [derivativeBound, dimension]
  have h : 220 * k + 1 ≤ (1000 * k + 1) * (2 * k + 1) := by nlinarith
  omega

theorem log_n_le_scale_div_four {n : ℕ} (hn : 10 ^ 9 ≤ n) :
    Real.log (n : ℝ) ≤ (scale n : ℝ) / 4 := by
  have hk : (300 : ℝ) ≤ scale n := by exact_mod_cast scale_ge_three_hundred hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hupper : (n : ℝ) < (101 * (scale n : ℝ)) ^ 2 := by
    exact_mod_cast lt_scale_upper_sq hn
  have hlog := Real.log_le_log hn0 hupper.le
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hsmall : Real.log (101 * (scale n : ℝ)) ≤
      Real.log (1008 * (scale n : ℝ)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  linarith [log_1008_mul_le hk]

theorem common_growth_exponent_le {k : ℕ} (hk : 300 ≤ k) :
    (1110 * (k : ℝ) + 1) * Real.log (1008 * (k : ℝ)) + 240 * (k : ℝ) ^ 2 ≤
      400 * (k : ℝ) ^ 2 := by
  have hkR : (300 : ℝ) ≤ k := by exact_mod_cast hk
  have h := mul_le_mul_of_nonneg_left (log_1008_mul_le hkR)
    (show (0 : ℝ) ≤ 1110 * (k : ℝ) + 1 by positivity)
  nlinarith only [h, hkR]

theorem common_growth_le_exp {k : ℕ} (hk : 300 ≤ k) :
    (1008 * (k : ℝ)) ^ (1110 * k + 1) * Real.exp (240 * (k : ℝ) ^ 2) ≤
      Real.exp (400 * (k : ℝ) ^ 2) := by
  have hB : (0 : ℝ) < 1008 * (k : ℝ) := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    positivity
  calc
    (1008 * (k : ℝ)) ^ (1110 * k + 1) * Real.exp (240 * (k : ℝ) ^ 2) =
        Real.exp ((1110 * k + 1 : ℕ) * Real.log (1008 * (k : ℝ))) *
          Real.exp (240 * (k : ℝ) ^ 2) := by
      rw [Real.exp_nat_mul, Real.exp_log hB]
    _ = Real.exp (((1110 * k + 1 : ℕ) : ℝ) * Real.log (1008 * (k : ℝ)) +
        240 * (k : ℝ) ^ 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (400 * (k : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
        common_growth_exponent_le hk

theorem log_four_dimension_le {k : ℕ} (hk : 300 ≤ k) :
    Real.log (4 * (dimension k : ℝ)) ≤ (k : ℝ) / 4 := by
  have hkR : (300 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : (dimension k : ℝ) ≤ 3003 * (k : ℝ) ^ 2 := by
    exact_mod_cast dimension_upper (show 1 ≤ k by omega)
  have hL0 : (0 : ℝ) < dimension k := by exact_mod_cast dimension_pos k
  have hbound : 4 * (dimension k : ℝ) ≤ (1008 * (k : ℝ)) ^ 2 := by
    nlinarith only [hL, sq_nonneg (k : ℝ)]
  have h := Real.log_le_log (by positivity : (0 : ℝ) < 4 * (dimension k : ℝ)) hbound
  rw [Real.log_pow] at h
  norm_num at h
  linarith [log_1008_mul_le hkR]

theorem analytic_exponent_le {k : ℕ} (hk : 300 ≤ k) :
    -(dimension k : ℝ) / 2 * Real.log 2 + 400 * (k : ℝ) ^ 2 +
        (derivativeBound k : ℝ) * Real.log 2 + Real.log (4 * (dimension k : ℝ)) ≤
      -90 * (k : ℝ) ^ 2 := by
  have hkR : (300 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 2000 * (k : ℝ) ^ 2 ≤ (dimension k : ℝ) := by
    exact_mod_cast dimension_lower k
  have hL0 : (0 : ℝ) ≤ dimension k := by positivity
  have hleft := mul_le_mul_of_nonneg_left half_le_log_two hL0
  have hright := mul_le_mul_of_nonneg_left log_two_le_one
    (show (0 : ℝ) ≤ derivativeBound k by positivity)
  have hlog := log_four_dimension_le hk
  simp only [derivativeBound, Nat.cast_mul, Nat.cast_ofNat] at hright ⊢
  have hh : 300 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hkR]
  nlinarith only [hleft, hright, hlog, hL, hh]

theorem denominator_exponent_le {k : ℕ} (_hk : 300 ≤ k) {q : ℝ}
    (hq : q ≤ (k : ℝ) / 4) :
    (derivativeBound k : ℝ) * q ≤ 30 * (k : ℝ) ^ 2 := by
  have h := mul_le_mul_of_nonneg_left hq
    (show (0 : ℝ) ≤ derivativeBound k by positivity)
  simp only [derivativeBound, Nat.cast_mul, Nat.cast_ofNat] at h ⊢
  nlinarith only [h, sq_nonneg (k : ℝ)]

theorem dimension_lt_n {n : ℕ} (hn : 10 ^ 9 ≤ n) : dimension (scale n) < n := by
  have hk := scale_ge_three_hundred hn
  have hL := dimension_upper (show 1 ≤ scale n by omega)
  have hn' := scale_sq_le n
  have hpos : 0 < scale n ^ 2 := by positivity
  nlinarith only [hL, hn', hpos]

theorem dimension_mul_log_two_lt_n {n : ℕ} (hn : 10 ^ 9 ≤ n) :
    (dimension (scale n) : ℝ) * Real.log 2 < (n : ℝ) := by
  have hL : (dimension (scale n) : ℝ) < n := by exact_mod_cast dimension_lt_n hn
  have h := mul_le_mul_of_nonneg_left log_two_le_one
    (show (0 : ℝ) ≤ dimension (scale n) by positivity)
  linarith

/-- The perturbation term remains bounded by one on the radius-two circle. -/
theorem error_radius_lt_one {n : ℕ} (hn : 10 ^ 9 ≤ n) :
    Real.exp (-(n : ℝ)) * (2 : ℝ) ^ dimension (scale n) < 1 := by
  have h := dimension_mul_log_two_lt_n hn
  rw [show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)],
    ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_one_iff]
  linarith

/-- The two determinant bounds are numerically incompatible. -/
theorem determinant_bounds_contradiction {k : ℕ} (hk : 300 ≤ k) {q d : ℝ}
    (hq : q ≤ (k : ℝ) / 4)
    (hlower : Real.exp (-(dimension k : ℝ) * (derivativeBound k : ℝ) * q) ≤ d)
    (hupper : d ≤ Real.exp ((dimension k : ℝ) *
      (-(dimension k : ℝ) / 2 * Real.log 2 + 400 * (k : ℝ) ^ 2 +
        (derivativeBound k : ℝ) * Real.log 2 + Real.log (4 * (dimension k : ℝ))))) :
    False := by
  have hL : (0 : ℝ) < dimension k := by exact_mod_cast dimension_pos k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hupper' := analytic_exponent_le hk
  have hlower' := denominator_exponent_le hk hq
  have hstrict :
      -(dimension k : ℝ) / 2 * Real.log 2 + 400 * (k : ℝ) ^ 2 +
        (derivativeBound k : ℝ) * Real.log 2 + Real.log (4 * (dimension k : ℝ)) <
      -(derivativeBound k : ℝ) * q := by
    nlinarith only [hupper', hlower', sq_pos_of_pos hk0]
  have hmul := mul_lt_mul_of_pos_left hstrict hL
  have hexp := Real.exp_lt_exp.mpr hmul
  have heq : (dimension k : ℝ) * (-(derivativeBound k : ℝ) * q) =
      -(dimension k : ℝ) * (derivativeBound k : ℝ) * q := by ring
  rw [heq] at hexp
  exact (not_lt_of_ge (hlower.trans hupper)) hexp

end P6_98.Parameters

/-!
Rational jets and determinant denominators

Every jet below is defined algebraically. The exact identity with the
corresponding differentiated exponential polynomial is a separate statement.
-/


namespace P6_98

open Finset

def rationalJet (n : ℕ) (j : ℤ) (τ t σ s : ℕ) : ℚ :=
  ∑ u ∈ range (σ + 1),
    (σ.choose u : ℚ) * (τ.descFactorial u : ℚ) * (s : ℚ) ^ (τ - u) *
      ((t : ℚ) * (j : ℚ) / (n : ℚ)) ^ (σ - u) * 10 ^ (t * s)

def integerJetNumerator (n : ℕ) (j : ℤ) (τ t σ s : ℕ) : ℤ :=
  ∑ u ∈ range (σ + 1),
    (σ.choose u : ℤ) * (τ.descFactorial u : ℤ) * (s : ℤ) ^ (τ - u) *
      ((t : ℤ) * j) ^ (σ - u) * (n : ℤ) ^ u * 10 ^ (t * s)

theorem clear_rational_power (n : ℕ) (hn : n ≠ 0) (a : ℚ)
    {σ u : ℕ} (hu : u ≤ σ) :
    (n : ℚ) ^ σ * (a / (n : ℚ)) ^ (σ - u) =
      a ^ (σ - u) * (n : ℚ) ^ u := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have he : (n : ℚ) ^ σ = (n : ℚ) ^ (σ - u) * (n : ℚ) ^ u := by
    rw [← pow_add, Nat.sub_add_cancel hu]
  rw [he, div_pow]
  field_simp [hnq]

theorem rationalJet_clear (n : ℕ) (hn : n ≠ 0) (j : ℤ) (τ t σ s : ℕ) :
    (n : ℚ) ^ σ * rationalJet n j τ t σ s =
      (integerJetNumerator n j τ t σ s : ℚ) := by
  unfold rationalJet integerJetNumerator
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  have hus : u ≤ σ := by simpa only [mem_range, Nat.lt_succ_iff] using hu
  have hclear := clear_rational_power n hn ((t : ℚ) * (j : ℚ)) hus
  calc
    (n : ℚ) ^ σ *
        ((σ.choose u : ℚ) * (τ.descFactorial u : ℚ) * (s : ℚ) ^ (τ - u) *
          ((t : ℚ) * (j : ℚ) / (n : ℚ)) ^ (σ - u) * 10 ^ (t * s)) =
      (σ.choose u : ℚ) * (τ.descFactorial u : ℚ) * (s : ℚ) ^ (τ - u) *
        ((n : ℚ) ^ σ * ((t : ℚ) * (j : ℚ) / (n : ℚ)) ^ (σ - u)) *
          10 ^ (t * s) := by ring
    _ = _ := by rw [hclear]; ring

theorem rationalJet_clear_larger (n : ℕ) (hn : n ≠ 0) (j : ℤ)
    (τ t σ s S : ℕ) (hσ : σ ≤ S) :
    (n : ℚ) ^ S * rationalJet n j τ t σ s =
      (((n : ℤ) ^ (S - σ) * integerJetNumerator n j τ t σ s : ℤ) : ℚ) := by
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← rationalJet_clear n hn j τ t σ s,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel hσ]

theorem rational_abs_lower_of_integral_multiple {q : ℚ} {D : ℕ}
    (hD : 0 < D) (hq : q ≠ 0) (hint : ∃ z : ℤ, (z : ℚ) = (D : ℚ) * q) :
    (D : ℚ)⁻¹ ≤ |q| := by
  obtain ⟨z, hz⟩ := hint
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hzq : (z : ℚ) ≠ 0 := by rw [hz]; exact mul_ne_zero hDq.ne' hq
  have hz0 : z ≠ 0 := by exact_mod_cast hzq
  have hunit : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hz0
  rw [hz, abs_mul, abs_of_pos hDq] at hunit
  exact (inv_le_iff_one_le_mul₀ hDq).mpr (by simpa only [mul_comm] using hunit)

theorem determinant_clear_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (D : ι → ℕ)
    (hclear : ∀ i j, ∃ z : ℤ, (z : ℚ) = (D i : ℚ) * A i j) :
    ∃ z : ℤ, (z : ℚ) = (∏ i, (D i : ℚ)) * A.det := by
  classical
  let B : Matrix ι ι ℤ := fun i j => Classical.choose (hclear i j)
  have hB : B.map (fun z : ℤ => (z : ℚ)) =
      Matrix.of (fun i j => (D i : ℚ) * A i j) := by
    ext i j
    exact Classical.choose_spec (hclear i j)
  refine ⟨B.det, ?_⟩
  rw [Int.cast_det, hB, Matrix.det_mul_column]

theorem determinant_denominator_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (D : ι → ℕ) (hD : ∀ i, 0 < D i)
    (hclear : ∀ i j, ∃ z : ℤ, (z : ℚ) = (D i : ℚ) * A i j)
    (hdet : A.det ≠ 0) :
    ((∏ i, D i : ℕ) : ℚ)⁻¹ ≤ |A.det| := by
  apply rational_abs_lower_of_integral_multiple
    (prod_pos (fun i _ => hD i)) hdet
  simpa only [Nat.cast_prod] using determinant_clear_rows A D hclear

theorem determinant_common_power_denominator_lower
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (n : ℕ) (hn : 0 < n) (S : ℕ)
    (hclear : ∀ i j, ∃ z : ℤ, (z : ℚ) = (n : ℚ) ^ S * A i j)
    (hdet : A.det ≠ 0) :
    ((n : ℚ) ^ (S * Fintype.card ι))⁻¹ ≤ |A.det| := by
  have h := determinant_denominator_lower A (fun _ => n ^ S)
    (fun _ => pow_pos hn S) (by simpa only [Nat.cast_pow] using hclear) hdet
  simpa only [prod_const, card_univ, Nat.cast_pow, pow_mul] using h

def rationalJetMatrix {ι : Type*} (n : ℕ) (j : ℤ)
    (τ t σ s : ι → ℕ) : Matrix ι ι ℚ :=
  fun i k => rationalJet n j (τ k) (t k) (σ i) (s i)

theorem rationalJetMatrix_det_lower
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : 0 < n) (j : ℤ) (τ t σ s : ι → ℕ)
    (S : ℕ) (hσ : ∀ i, σ i ≤ S)
    (hdet : (rationalJetMatrix n j τ t σ s).det ≠ 0) :
    ((n : ℚ) ^ (S * Fintype.card ι))⁻¹ ≤
      |(rationalJetMatrix n j τ t σ s).det| := by
  apply determinant_common_power_denominator_lower _ n hn S _ hdet
  intro i k
  refine ⟨(n : ℤ) ^ (S - σ i) *
    integerJetNumerator n j (τ k) (t k) (σ i) (s i), ?_⟩
  exact (rationalJet_clear_larger n hn.ne' j (τ k) (t k) (σ i) (s i) S (hσ i)).symm

theorem rationalJetMatrix_det_lower_real
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : 0 < n) (j : ℤ) (τ t σ s : ι → ℕ)
    (S : ℕ) (hσ : ∀ i, σ i ≤ S)
    (hdet : (rationalJetMatrix n j τ t σ s).det ≠ 0) :
    ((n : ℝ) ^ (S * Fintype.card ι))⁻¹ ≤
      |((rationalJetMatrix n j τ t σ s).det : ℝ)| := by
  have h := (Rat.cast_le (K := ℝ)).mpr
    (rationalJetMatrix_det_lower n hn j τ t σ s S hσ hdet)
  simpa only [Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, Rat.cast_abs] using h

end P6_98

namespace P6_98.Zero

open Polynomial Finset Matrix

variable {K : Type*} [Field K]

def twistDeriv (c : K) : Module.End K K[X] :=
  Polynomial.derivative + c • LinearMap.id

def twistIter (c : K) (r : ℕ) : Module.End K K[X] :=
  twistDeriv c ^ r

theorem twistDeriv_apply (c : K) (p : K[X]) :
    twistDeriv c p = p.derivative + c • p := rfl

theorem twistIter_zero (c : K) (p : K[X]) : twistIter c 0 p = p := rfl

theorem twistIter_succ (c : K) (r : ℕ) (p : K[X]) :
    twistIter c (r + 1) p = twistDeriv c (twistIter c r p) := by
  simp only [twistIter, pow_succ', Module.End.mul_apply]

theorem twistIter_add (c : K) (r s : ℕ) (p : K[X]) :
    twistIter c (r + s) p = twistIter c r (twistIter c s p) := by
  simp only [twistIter, pow_add, Module.End.mul_apply]

theorem natDegree_twistDeriv_le (c : K) (p : K[X]) (d : ℕ)
    (hp : p.natDegree ≤ d) : (twistDeriv c p).natDegree ≤ d := by
  rw [twistDeriv_apply]
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_derivative_le p).trans ((Nat.sub_le _ _).trans hp))
    ((natDegree_smul_le c p).trans hp))

theorem natDegree_twistIter_le (c : K) (r : ℕ) (p : K[X]) (d : ℕ)
    (hp : p.natDegree ≤ d) : (twistIter c r p).natDegree ≤ d := by
  induction r with
  | zero => exact hp
  | succ r ih =>
      rw [twistIter_succ]
      exact natDegree_twistDeriv_le c _ d ih

theorem coeff_twistDeriv_top (c : K) (p : K[X]) (d : ℕ)
    (hp : p.natDegree ≤ d) : (twistDeriv c p).coeff d = c * p.coeff d := by
  rw [twistDeriv_apply, coeff_add, coeff_derivative, coeff_smul,
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < d + 1)]
  simp

theorem coeff_twistIter_top (c : K) (r : ℕ) (p : K[X]) (d : ℕ)
    (hp : p.natDegree ≤ d) : (twistIter c r p).coeff d = c ^ r * p.coeff d := by
  induction r with
  | zero => simp [twistIter_zero]
  | succ r ih =>
      rw [twistIter_succ, coeff_twistDeriv_top c _ d
        (natDegree_twistIter_le c r p d hp), ih, pow_succ']
      exact (mul_assoc _ _ _).symm

theorem coeff_prod_top {ι : Type*} (s : Finset ι) (p : ι → K[X]) (d : ι → ℕ)
    (hp : ∀ i ∈ s, (p i).natDegree ≤ d i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (p i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
      rw [coeff_mul_add_eq_of_natDegree_le (hp a (by simp))]
      · rw [ih (fun i hi => hp i (by simp [hi]))]
      · exact (natDegree_prod_le s p).trans (Finset.sum_le_sum
          (fun i hi => hp i (by simp [hi])))

theorem natDegree_det_le_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K[X]) (d : ι → ℕ)
    (hA : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.natDegree ≤ ∑ j, d j := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro e he
  exact (natDegree_smul_le (Equiv.Perm.sign e) _).trans
    ((natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun j _ => hA (e j) j)))

theorem coeff_det_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K[X]) (d : ι → ℕ)
    (hA : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.coeff (∑ j, d j) =
      (Matrix.of fun i j => (A i j).coeff (d j)).det := by
  rw [Matrix.det_apply, finsetSum_coeff, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro e he
  rw [coeff_smul, coeff_prod_top _ _ d (fun j _ => hA (e j) j)]
  rfl

def twistMatrix {r : ℕ} (c : Fin r → K) (p : Fin r → K[X]) :
    Matrix (Fin r) (Fin r) K[X] :=
  fun i j => twistIter (c j) i.val (p j)

theorem twistMatrix_natDegree {r : ℕ} (c : Fin r → K) (p : Fin r → K[X]) :
    (twistMatrix c p).det.natDegree ≤ ∑ j, (p j).natDegree := by
  apply natDegree_det_le_col
  intro i j
  exact natDegree_twistIter_le _ _ _ _ le_rfl

theorem twistMatrix_top_coefficient {r : ℕ} (c : Fin r → K) (p : Fin r → K[X]) :
    (twistMatrix c p).det.coeff (∑ j, (p j).natDegree) =
      (∏ j, (p j).leadingCoeff) * (Matrix.vandermonde c).det := by
  rw [coeff_det_top (twistMatrix c p) (fun j => (p j).natDegree)
    (fun i j => natDegree_twistIter_le _ _ _ _ le_rfl)]
  have hmat : (Matrix.of fun i j =>
      (twistMatrix c p i j).coeff (p j).natDegree) =
      (fun i j => (p j).leadingCoeff * (Matrix.vandermonde c).transpose i j) := by
    ext i j
    simp only [Matrix.of_apply, twistMatrix, coeff_twistIter_top _ _ _ _ le_rfl,
      Matrix.transpose_apply, Matrix.vandermonde_apply, leadingCoeff]
    exact mul_comm _ _
  rw [hmat]
  change (Matrix.of fun i j => (p j).leadingCoeff *
    (Matrix.vandermonde c).transpose i j).det = _
  rw [Matrix.det_mul_row, Matrix.det_transpose]

theorem twistMatrix_det_ne_zero {r : ℕ} (c : Fin r → K) (p : Fin r → K[X])
    (hc : Function.Injective c) (hp : ∀ j, p j ≠ 0) : (twistMatrix c p).det ≠ 0 := by
  intro hz
  have hprod : (∏ j, (p j).leadingCoeff) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact leadingCoeff_ne_zero.mpr (hp j)
  have hv : (Matrix.vandermonde c).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hc
  have h := twistMatrix_top_coefficient c p
  rw [hz, coeff_zero] at h
  exact mul_ne_zero hprod hv h.symm

theorem scalar_id_pow_apply (c : K) (r : ℕ) (p : K[X]) :
    ((c • (LinearMap.id : Module.End K K[X])) ^ r) p = c ^ r • p := by
  induction r generalizing p with
  | zero => simp
  | succ r ih =>
      rw [pow_succ, Module.End.mul_apply, ih]
      simp [smul_smul, pow_succ]

theorem twistIter_eq_sum (c : K) (r : ℕ) (p : K[X]) :
    twistIter c r p = ∑ u ∈ range (r + 1),
      ((r.choose u : K) * c ^ u) • (derivative^[r - u] p) := by
  have hc : Commute (c • (LinearMap.id : Module.End K K[X])) derivative := by
    show (c • LinearMap.id) * derivative = derivative * (c • LinearMap.id)
    ext q
    simp [Module.End.mul_apply]
  rw [twistIter, twistDeriv, add_comm, hc.add_pow]
  simp only [LinearMap.sum_apply]
  apply sum_congr rfl
  intro u hu
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply,
    scalar_id_pow_apply, Module.End.pow_apply, iterate_derivative_smul]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, mul_comm]

def localExp (c x : K) (S : ℕ) : K[X] :=
  ∑ u ∈ range S, (c ^ u / (u.factorial : K)) • (X - C x) ^ u

theorem eval_iterate_derivative_X_sub_pow (x : K) (m u : ℕ) :
    (derivative^[u] ((X - C x) ^ m)).eval x =
      if m = u then (u.factorial : K) else 0 := by
  by_cases h : m = u
  · subst m
    simp [iterate_derivative_X_sub_pow_self]
  · rw [if_neg h, iterate_derivative_X_sub_pow, eval_smul, eval_pow, eval_sub,
      eval_X, eval_C, sub_self]
    rcases lt_or_gt_of_ne h with hm | hm
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm, zero_smul]
    · rw [zero_pow (by omega : m - u ≠ 0), smul_zero]

theorem sum_rootMultiplicity_le_natDegree {ι : Type*} [Fintype ι]
    (p : K[X]) (x : ι → K) (hx : Function.Injective x) :
    ∑ i, p.rootMultiplicity (x i) ≤ p.natDegree := by
  classical
  calc
    ∑ i, p.rootMultiplicity (x i)
        = ∑ a ∈ Finset.image x Finset.univ, p.rootMultiplicity a :=
      (Finset.sum_image (f := fun a : K => p.rootMultiplicity a)
        (s := Finset.univ) (g := x) hx.injOn).symm
    _ = ∑ a ∈ Finset.image x Finset.univ, p.roots.count a := by
          simp only [count_roots]
    _ ≤ ∑ a ∈ Finset.image x Finset.univ ∪ p.roots.toFinset, p.roots.count a :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = p.roots.card := Multiset.sum_count_eq_card
      (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ p.natDegree := card_roots' p

variable [CharZero K]

theorem localExp_derivative_eval (c x : K) (S u : ℕ) (hu : u < S) :
    (derivative^[u] (localExp c x S)).eval x = c ^ u := by
  classical
  rw [localExp, iterate_derivative_sum, eval_finsetSum]
  simp only [iterate_derivative_smul, eval_smul, eval_iterate_derivative_X_sub_pow]
  rw [sum_eq_single_of_mem u (mem_range.mpr hu)]
  · simp [Nat.factorial_ne_zero]
  · intro b hb hbu
    simp [hbu]

theorem localExp_eval (c x : K) (S : ℕ) (hS : 0 < S) :
    (localExp c x S).eval x = 1 := by
  simpa using localExp_derivative_eval c x S 0 hS

theorem eval_derivative_mul_localExp (c x : K) (S u : ℕ) (hu : u < S)
    (p : K[X]) :
    (derivative^[u] (p * localExp c x S)).eval x = (twistIter c u p).eval x := by
  rw [iterate_derivative_mul, eval_finsetSum, twistIter_eq_sum, eval_finsetSum]
  apply sum_congr rfl
  intro b hb
  rw [eval_smul, eval_mul, localExp_derivative_eval c x S b
    (lt_of_le_of_lt (by simpa using mem_range.mp hb) hu), eval_smul]
  simp [nsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm]

theorem pow_dvd_of_derivative_eval_zero (p : K[X]) (x : K) (m : ℕ)
    (hp : ∀ u < m, (derivative^[u] p).eval x = 0) :
    (X - C x) ^ m ∣ p := by
  by_cases hz : p = 0
  · simp [hz]
  cases m with
  | zero => simp
  | succ m =>
      apply (le_rootMultiplicity_iff hz).mp
      exact lt_rootMultiplicity_of_isRoot_iterate_derivative hz
        (fun u hu => hp u (by omega))

theorem pow_dvd_twist_combination {r : ℕ} (c : Fin r → K) (p : Fin r → K[X])
    (x : K) (y : Fin r → K) (S σ m : ℕ) (hm : σ + m ≤ S)
    (hz : ∀ u < S, ∑ i, (twistIter (c i) u (p i)).eval x * y i = 0) :
    (X - C x) ^ m ∣ ∑ i,
      twistIter (c i) σ (p i) * (y i • localExp (c i) x S) := by
  apply pow_dvd_of_derivative_eval_zero
  intro u hu
  rw [iterate_derivative_sum, eval_finsetSum]
  have hs : σ + u < S := by omega
  convert hz (σ + u) hs using 1
  apply sum_congr rfl
  intro i hi
  rw [mul_smul_comm, iterate_derivative_smul, eval_smul,
    eval_derivative_mul_localExp (c i) x S u (by omega),
    ← twistIter_add, Nat.add_comm u σ]
  exact mul_comm _ _

theorem pow_dvd_twistMatrix_det {r : ℕ} (c : Fin r → K) (p : Fin r → K[X])
    (hc : Function.Injective c) (hp : ∀ i, p i ≠ 0)
    (x : K) (y : Fin r → K) (hy : ∃ i, y i ≠ 0) (S : ℕ) (hS : r ≤ S)
    (hz : ∀ u < S, ∑ i, (twistIter (c i) u (p i)).eval x * y i = 0) :
    (X - C x) ^ (S - r) ∣ (twistMatrix c p).det := by
  classical
  let A := twistMatrix c p
  let v : Fin r → K[X] := fun i => y i • localExp (c i) x S
  have hdet : A.det ≠ 0 := twistMatrix_det_ne_zero c p hc hp
  have hdiv : ∀ i, (X - C x) ^ (S - r) ∣ (A *ᵥ v) i := by
    intro i
    exact pow_dvd_twist_combination c p x y S i.val (S - r) (by omega) hz
  obtain ⟨j, hj⟩ := hy
  have hSpos : 0 < S := lt_of_lt_of_le (Nat.zero_lt_of_lt j.isLt) hS
  have hv : (v j).eval x ≠ 0 := by
    simpa [v, eval_smul, localExp_eval _ _ _ hSpos] using hj
  have hv0 : v j ≠ 0 := by
    intro h
    exact hv (by rw [h, eval_zero])
  have hd : (X - C x) ^ (S - r) ∣ A.det * v j := by
    have hd' : (X - C x) ^ (S - r) ∣ (A.adjugate *ᵥ (A *ᵥ v)) j := by
      change (X - C x) ^ (S - r) ∣ ∑ i, A.adjugate j i * (A *ᵥ v) i
      apply Finset.dvd_sum
      intro i hi
      exact dvd_mul_of_dvd_right (hdiv i) _
    simpa only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] using hd'
  apply (le_rootMultiplicity_iff hdet).mp
  have hm := (le_rootMultiplicity_iff (mul_ne_zero hdet hv0)).mpr hd
  rwa [rootMultiplicity_mul (mul_ne_zero hdet hv0),
    rootMultiplicity_eq_zero hv, add_zero] at hm

theorem zero_count_bound {r m : ℕ} (c : Fin r → K) (p : Fin r → K[X])
    (hc : Function.Injective c) (hp : ∀ i, p i ≠ 0)
    (x : Fin m → K) (hx : Function.Injective x)
    (y : Fin m → Fin r → K) (hy : ∀ j, ∃ i, y j i ≠ 0)
    (S T : ℕ) (hS : r ≤ S) (hT : ∀ i, (p i).natDegree ≤ T)
    (hz : ∀ j, ∀ u < S, ∑ i, (twistIter (c i) u (p i)).eval (x j) * y j i = 0) :
    m * (S - r) ≤ r * T := by
  have hd := twistMatrix_det_ne_zero c p hc hp
  calc
    m * (S - r) = ∑ j : Fin m, (S - r) := by simp
    _ ≤ ∑ j : Fin m, (twistMatrix c p).det.rootMultiplicity (x j) := by
      apply sum_le_sum
      intro j hj
      exact (le_rootMultiplicity_iff hd).mpr
        (pow_dvd_twistMatrix_det c p hc hp (x j) (y j) (hy j) S hS (hz j))
    _ ≤ (twistMatrix c p).det.natDegree := sum_rootMultiplicity_le_natDegree _ x hx
    _ ≤ ∑ i, (p i).natDegree := twistMatrix_natDegree c p
    _ ≤ ∑ i : Fin r, T := sum_le_sum (fun i hi => hT i)
    _ = r * T := by simp

theorem zero_estimate {r m : ℕ} (c : Fin r → K) (p : Fin r → K[X])
    (hc : Function.Injective c) (x : Fin m → K) (hx : Function.Injective x)
    (y : Fin m → Fin r → K) (hy : ∀ j i, y j i ≠ 0)
    (S T : ℕ) (hS : r ≤ S) (hT : ∀ i, (p i).natDegree ≤ T)
    (hsize : r * (T + m) < m * S)
    (hz : ∀ j, ∀ u < S, ∑ i, (twistIter (c i) u (p i)).eval (x j) * y j i = 0) :
    ∀ i, p i = 0 := by
  classical
  intro i
  by_contra hi
  let I := {i : Fin r // p i ≠ 0}
  let q := Fintype.card I
  let e : Fin q ≃ I := (Fintype.equivFin I).symm
  let f : Fin q → Fin r := fun a => (e a).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hq : q ≤ r := by
    simpa [q, I] using Fintype.card_subtype_le (fun i : Fin r => p i ≠ 0)
  have hqn : ∃ a : Fin q, f a = i := ⟨e.symm ⟨i, hi⟩, by simp [f]⟩
  obtain ⟨a, ha⟩ := hqn
  have hp' : ∀ a, p (f a) ≠ 0 := fun a => (e a).property
  have hz' (j : Fin m) (u : ℕ) (hu : u < S) :
      ∑ a, (twistIter (c (f a)) u (p (f a))).eval (x j) * y j (f a) = 0 := by
    calc
      _ = ∑ i, (twistIter (c i) u (p i)).eval (x j) * y j i := by
        apply Fintype.sum_of_injective f hf
        · intro b hb
          by_cases hpb : p b = 0
          · simp [hpb, twistIter]
          · exact False.elim (hb ⟨e.symm ⟨b, hpb⟩, by simp [f]⟩)
        · intro b
          rfl
      _ = 0 := hz j u hu
  have hcount := zero_count_bound (fun a => c (f a)) (fun a => p (f a))
    (hc.comp hf) hp' x hx (fun j a => y j (f a))
    (fun j => ⟨a, hy j (f a)⟩) S T (hq.trans hS) (fun a => hT (f a)) hz'
  have heq : m * S = m * (S - q) + m * q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (hq.trans hS)]
  have hbound : q * (T + m) ≤ r * (T + m) := Nat.mul_le_mul_right _ hq
  nlinarith only [hcount, heq, hbound, hsize]

end P6_98.Zero

/-!
Selecting a nonsingular square matrix from an injective rectangular matrix

A linear left inverse exists over a field. Expanding the determinant of its
product with the rectangular matrix in the rows selects a nonzero square
minor. No explicit basis enumeration or matrix elimination is required.
-/


namespace P6_98

open scoped BigOperators

variable {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- Row multilinearity, before terms with repeated selections are discarded. -/
theorem det_mul_eq_sum_row_selection [CommRing K]
    (B : Matrix I J K) (A : Matrix J I K) :
    (B * A).det = ∑ select : I → J,
      (∏ i, B i (select i)) * Matrix.det (fun i k => A (select i) k) := by
  classical
  let F : MultilinearMap K (fun _ : I => I → K) K :=
    Matrix.detRowAlternating.toMultilinearMap
  have hBA : B * A = fun i => ∑ j, B i j • A j := by
    ext i k
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hBA]
  change F (fun i => ∑ j, B i j • A j) = _
  rw [F.map_sum]
  apply Finset.sum_congr rfl
  intro select _
  change F (fun i => B i (select i) • A (select i)) =
    (∏ i, B i (select i)) * F (fun i => A (select i))
  simpa only [smul_eq_mul] using
    F.map_smul_univ (fun i => B i (select i)) (fun i => A (select i))

/-- A trivial right kernel supplies a square minor with nonzero determinant. -/
theorem exists_nonzero_minor_of_kernel [Field K] (A : Matrix J I K)
    (hA : ∀ v : I → K, (∀ j, ∑ i, A j i * v i = 0) → v = 0) :
    ∃ select : I → J, Matrix.det (fun i k => A (select i) k) ≠ 0 := by
  classical
  have hker : LinearMap.ker (Matrix.toLin' A) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply hA v
    intro j
    have h := congr_fun hv j
    simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] using h
  obtain ⟨g, hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective hker
  let B : Matrix I J K := LinearMap.toMatrix' g
  have hBA : B * A = 1 := by
    calc
      B * A = LinearMap.toMatrix' (g.comp (Matrix.toLin' A)) := by
        rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin']
      _ = 1 := by rw [hg, LinearMap.toMatrix'_id]
  by_contra hnone
  have hzero (select : I → J) :
      Matrix.det (fun i k => A (select i) k) = 0 := by
    by_contra hdet
    exact hnone ⟨select, hdet⟩
  have hz : (B * A).det = 0 := by
    rw [det_mul_eq_sum_row_selection]
    simp only [hzero, mul_zero, Finset.sum_const_zero]
  rw [hBA, Matrix.det_one] at hz
  exact one_ne_zero hz

/-- Nonvanishing automatically makes the selected row indices distinct. -/
theorem exists_injective_nonzero_minor_of_kernel [Field K] (A : Matrix J I K)
    (hA : ∀ v : I → K, (∀ j, ∑ i, A j i * v i = 0) → v = 0) :
    ∃ select : I → J, Function.Injective select ∧
      Matrix.det (fun i k => A (select i) k) ≠ 0 := by
  obtain ⟨select, hdet⟩ := exists_nonzero_minor_of_kernel A hA
  refine ⟨select, ?_, hdet⟩
  intro i j hij
  by_contra hne
  apply hdet
  exact Matrix.det_zero_of_row_eq hne (congrArg A hij)

end P6_98

namespace P6_98.Jets

open Finset

def theta : ℝ := Real.log 10

def jetSum (τ σ : ℕ) (z : ℂ) (v : ℕ → ℂ) : ℂ :=
  ∑ u ∈ range (σ + 1),
    (σ.choose u : ℂ) * (τ.descFactorial u : ℂ) * z ^ (τ - u) * v (σ - u)

def jetPolynomial (β : ℂ) (τ t σ : ℕ) (z : ℂ) : ℂ :=
  jetSum τ σ z (fun r => ((t : ℂ) * β) ^ r)

def complexJet (β : ℂ) (τ t σ : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((theta : ℂ) * (t : ℂ) * z) * jetPolynomial β τ t σ z

def monomialExponential (τ t : ℕ) (z : ℂ) : ℂ :=
  z ^ τ * Complex.exp ((theta : ℂ) * (t : ℂ) * z)

theorem theta_nonneg : 0 ≤ theta := Real.log_nonneg (by norm_num)

theorem theta_le_three : theta ≤ 3 := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 10)).mpr
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem norm_theta_le_three : ‖(theta : ℂ)‖ ≤ 3 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg theta_nonneg] using
    theta_le_three

theorem iteratedDeriv_monomialExponential (τ t σ : ℕ) (z : ℂ) :
    iteratedDeriv σ (monomialExponential τ t) z = complexJet theta τ t σ z := by
  unfold monomialExponential complexJet jetPolynomial jetSum
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
  simp_rw [iteratedDeriv_pow, iteratedDeriv_cexp_const_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  ring

theorem analyticAt_complexJet (β : ℂ) (τ t σ : ℕ) (z : ℂ) :
    AnalyticAt ℂ (complexJet β τ t σ) z := by
  unfold complexJet jetPolynomial jetSum
  fun_prop

theorem exp_theta_nat_mul (t s : ℕ) :
    Complex.exp ((theta : ℂ) * (t : ℂ) * (s : ℂ)) = (10 : ℂ) ^ (t * s) := by
  have he : (theta : ℂ) * (t : ℂ) * (s : ℂ) = ((t * s : ℕ) : ℂ) * theta := by
    push_cast
    ring
  rw [he, Complex.exp_nat_mul, ← Complex.ofReal_exp]
  simp [theta, Real.exp_log (by norm_num : (0 : ℝ) < 10)]

theorem complexJet_rat_node (n : ℕ) (j : ℤ) (τ t σ s : ℕ) :
    complexJet ((j : ℂ) / (n : ℂ)) τ t σ s =
      (P6_98.rationalJet n j τ t σ s : ℂ) := by
  unfold complexJet jetPolynomial jetSum P6_98.rationalJet
  rw [exp_theta_nat_mul]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  simp only [div_eq_mul_inv]
  ring

theorem norm_jetSum_le {τ T σ : ℕ} {z : ℂ} {R F C : ℝ} {v : ℕ → ℂ}
    (hτ : τ ≤ T) (hR : 1 ≤ R) (_hF : 0 ≤ F) (_hC : 0 ≤ C)
    (hz : ‖z‖ ≤ R) (hv : ∀ r ≤ σ, ‖v r‖ ≤ C * F ^ r) :
    ‖jetSum τ σ z v‖ ≤ C * R ^ T * ((T : ℝ) + F) ^ σ := by
  unfold jetSum
  calc
    ‖∑ u ∈ range (σ + 1),
        (σ.choose u : ℂ) * (τ.descFactorial u : ℂ) * z ^ (τ - u) * v (σ - u)‖ ≤
      ∑ u ∈ range (σ + 1),
        ‖(σ.choose u : ℂ) * (τ.descFactorial u : ℂ) * z ^ (τ - u) * v (σ - u)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ u ∈ range (σ + 1),
        (σ.choose u : ℝ) * (T : ℝ) ^ u * R ^ T * (C * F ^ (σ - u)) := by
      apply sum_le_sum
      intro u hu
      have hfall : (τ.descFactorial u : ℝ) ≤ (T : ℝ) ^ u := by
        exact_mod_cast (Nat.descFactorial_le_pow τ u).trans (Nat.pow_le_pow_left hτ u)
      have hzpow : ‖z‖ ^ (τ - u) ≤ R ^ T :=
        (pow_le_pow_left₀ (norm_nonneg z) hz _).trans
          (pow_le_pow_right₀ hR ((Nat.sub_le τ u).trans hτ))
      simp only [norm_mul, norm_pow, Complex.norm_natCast]
      apply mul_le_mul
      · exact mul_le_mul
          (mul_le_mul_of_nonneg_left hfall (Nat.cast_nonneg _)) hzpow
          (by positivity) (by positivity)
      · exact hv (σ - u) (Nat.sub_le _ _)
      · exact norm_nonneg _
      · positivity
    _ = C * R ^ T * ((T : ℝ) + F) ^ σ := by
      rw [add_pow, mul_sum]
      apply sum_congr rfl
      intro u hu
      ring

theorem norm_frequency_le {β : ℂ} {t U : ℕ}
    (hβ : ‖β‖ ≤ 4) (ht : t ≤ U) : ‖(t : ℂ) * β‖ ≤ 4 * (U : ℝ) := by
  rw [norm_mul, Complex.norm_natCast]
  have htR : (t : ℝ) ≤ U := by exact_mod_cast ht
  calc
    (t : ℝ) * ‖β‖ ≤ (t : ℝ) * 4 :=
      mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg _)
    _ ≤ 4 * (U : ℝ) := by linarith

theorem norm_jetPolynomial_le {β z : ℂ} {τ t σ T U : ℕ} {R : ℝ}
    (hβ : ‖β‖ ≤ 4) (hτ : τ ≤ T) (ht : t ≤ U) (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖jetPolynomial β τ t σ z‖ ≤ R ^ T * ((T : ℝ) + 4 * U) ^ σ := by
  apply (norm_jetSum_le hτ hR (by positivity) (by norm_num) hz
    (v := fun r => ((t : ℂ) * β) ^ r) (C := 1) (F := 4 * (U : ℝ)) ?_).trans_eq (by ring)
  intro r hr
  simpa only [norm_pow, one_mul] using
    pow_le_pow_left₀ (norm_nonneg ((t : ℂ) * β)) (norm_frequency_le hβ ht) r

theorem norm_pow_sub_pow_le (a b : ℂ) (C : ℝ)
    (hC : 1 ≤ C) (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) (r : ℕ) :
    ‖a ^ r - b ^ r‖ ≤ (r : ℝ) * C ^ r * ‖a - b‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hC0 : 0 ≤ C := by linarith
      have he : a ^ (r + 1) - b ^ (r + 1) =
          a ^ r * (a - b) + (a ^ r - b ^ r) * b := by ring
      have hpow : ‖a‖ ^ r ≤ C ^ r := pow_le_pow_left₀ (norm_nonneg a) ha r
      calc
        ‖a ^ (r + 1) - b ^ (r + 1)‖ ≤
            ‖a‖ ^ r * ‖a - b‖ + ‖a ^ r - b ^ r‖ * ‖b‖ := by
          rw [he]
          exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, norm_pow])
        _ ≤ C ^ r * ‖a - b‖ + ((r : ℝ) * C ^ r * ‖a - b‖) * C :=
          add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
            (mul_le_mul ih hb (norm_nonneg _) (by positivity))
        _ = (1 + (r : ℝ) * C) * (C ^ r * ‖a - b‖) := by ring
        _ ≤ (C + (r : ℝ) * C) * (C ^ r * ‖a - b‖) :=
          mul_le_mul_of_nonneg_right (add_le_add hC le_rfl)
            (mul_nonneg (pow_nonneg hC0 _) (norm_nonneg _))
        _ = ((r + 1 : ℕ) : ℝ) * C ^ (r + 1) * ‖a - b‖ := by
          push_cast
          ring

theorem norm_frequency_pow_sub_pow_le {β γ : ℂ} {t U r σ : ℕ}
    (hβ : ‖β‖ ≤ 4) (hγ : ‖γ‖ ≤ 4) (ht : t ≤ U) (hr : r ≤ σ) :
    ‖((t : ℂ) * β) ^ r - ((t : ℂ) * γ) ^ r‖ ≤
      (‖β - γ‖ * (σ : ℝ)) * (4 * (U : ℝ)) ^ r := by
  rw [mul_pow, mul_pow, ← mul_sub, norm_mul, norm_pow, Complex.norm_natCast]
  have htR : (t : ℝ) ≤ U := by exact_mod_cast ht
  have hrR : (r : ℝ) ≤ σ := by exact_mod_cast hr
  calc
    (t : ℝ) ^ r * ‖β ^ r - γ ^ r‖ ≤
        (U : ℝ) ^ r * ((r : ℝ) * 4 ^ r * ‖β - γ‖) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) htR r)
        (norm_pow_sub_pow_le β γ 4 (by norm_num) hβ hγ r)
        (norm_nonneg _) (by positivity)
    _ ≤ (U : ℝ) ^ r * ((σ : ℝ) * 4 ^ r * ‖β - γ‖) := by gcongr
    _ = (‖β - γ‖ * (σ : ℝ)) * (4 * (U : ℝ)) ^ r := by rw [mul_pow]; ring

theorem norm_jetPolynomial_sub_le {β γ z : ℂ} {τ t σ T U : ℕ} {R : ℝ}
    (hβ : ‖β‖ ≤ 4) (hγ : ‖γ‖ ≤ 4)
    (hτ : τ ≤ T) (ht : t ≤ U) (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖jetPolynomial β τ t σ z - jetPolynomial γ τ t σ z‖ ≤
      ‖β - γ‖ * (σ : ℝ) * R ^ T * ((T : ℝ) + 4 * U) ^ σ := by
  have he : jetPolynomial β τ t σ z - jetPolynomial γ τ t σ z =
      jetSum τ σ z (fun r => ((t : ℂ) * β) ^ r - ((t : ℂ) * γ) ^ r) := by
    simp only [jetPolynomial, jetSum, sum_sub_distrib, mul_sub]
  rw [he]
  exact norm_jetSum_le hτ hR (by positivity) (by positivity) hz
    (fun r hr => norm_frequency_pow_sub_pow_le hβ hγ ht hr)

theorem norm_exponential_factor_le {t U : ℕ} {z : ℂ} {R : ℝ}
    (ht : t ≤ U) (hz : ‖z‖ ≤ R) :
    ‖Complex.exp ((theta : ℂ) * (t : ℂ) * z)‖ ≤
      Real.exp (3 * (U : ℝ) * R) := by
  apply (Complex.norm_exp_le_exp_norm _).trans
  apply Real.exp_le_exp.mpr
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have htR : (t : ℝ) ≤ U := by exact_mod_cast ht
  exact mul_le_mul
    (mul_le_mul norm_theta_le_three htR (Nat.cast_nonneg _) (by norm_num))
    hz (norm_nonneg _) (by positivity)

theorem norm_complexJet_le {β z : ℂ} {τ t σ T U : ℕ} {R : ℝ}
    (hβ : ‖β‖ ≤ 4) (hτ : τ ≤ T) (ht : t ≤ U) (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖complexJet β τ t σ z‖ ≤
      R ^ T * ((T : ℝ) + 4 * U) ^ σ * Real.exp (3 * (U : ℝ) * R) := by
  rw [complexJet, norm_mul]
  apply (mul_le_mul (norm_exponential_factor_le ht hz)
    (norm_jetPolynomial_le hβ hτ ht hR hz) (norm_nonneg _) (Real.exp_pos _).le).trans_eq
  ring

theorem norm_complexJet_sub_le {β γ z : ℂ} {τ t σ T U : ℕ} {R : ℝ}
    (hβ : ‖β‖ ≤ 4) (hγ : ‖γ‖ ≤ 4)
    (hτ : τ ≤ T) (ht : t ≤ U) (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖complexJet β τ t σ z - complexJet γ τ t σ z‖ ≤
      ‖β - γ‖ * (σ : ℝ) * R ^ T * ((T : ℝ) + 4 * U) ^ σ *
        Real.exp (3 * (U : ℝ) * R) := by
  rw [complexJet, complexJet, ← mul_sub, norm_mul]
  apply (mul_le_mul (norm_exponential_factor_le ht hz)
    (norm_jetPolynomial_sub_le hβ hγ hτ ht hR hz)
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq
  ring

theorem power_envelope {R B : ℝ} {T σ S : ℕ}
    (hR : 0 ≤ R) (hRB : R ≤ B) (hB : 1 ≤ B) (hσ : σ ≤ S) :
    R ^ T * B ^ σ ≤ B ^ (T + S + 1) := by
  have hB0 : 0 ≤ B := by linarith
  calc
    R ^ T * B ^ σ ≤ B ^ T * B ^ S :=
      mul_le_mul (pow_le_pow_left₀ hR hRB T) (pow_le_pow_right₀ hB hσ)
        (pow_nonneg hB0 _) (pow_nonneg hB0 _)
    _ = B ^ (T + S) := (pow_add _ _ _).symm
    _ ≤ B ^ (T + S + 1) := pow_le_pow_right₀ hB (by omega)

theorem scaled_power_envelope {R B : ℝ} {T σ S : ℕ}
    (hR : 0 ≤ R) (hRB : R ≤ B) (hB : 1 ≤ B) (hσ : σ ≤ S) (hS : (S : ℝ) ≤ B) :
    (σ : ℝ) * R ^ T * B ^ σ ≤ B ^ (T + S + 1) := by
  have hB0 : 0 ≤ B := by linarith
  have hσR : (σ : ℝ) ≤ B := (by exact_mod_cast hσ : (σ : ℝ) ≤ S).trans hS
  calc
    (σ : ℝ) * R ^ T * B ^ σ ≤ B * B ^ T * B ^ S :=
      mul_le_mul
        (mul_le_mul hσR (pow_le_pow_left₀ hR hRB T) (pow_nonneg hR _) hB0)
        (pow_le_pow_right₀ hB hσ) (pow_nonneg hB0 _) (by positivity)
    _ = B ^ (T + S + 1) := by rw [pow_succ, pow_add]; ring

theorem norm_scaled_node_le {k s : ℕ} {z : ℂ}
    (hs : s ≤ 20 * k) (hz : ‖z‖ ≤ 2) : ‖(s : ℂ) * z‖ ≤ 40 * (k : ℝ) := by
  rw [norm_mul, Complex.norm_natCast]
  have hsR : (s : ℝ) ≤ 20 * (k : ℝ) := by exact_mod_cast hs
  calc
    (s : ℝ) * ‖z‖ ≤ (20 * (k : ℝ)) * 2 :=
      mul_le_mul hsR hz (norm_nonneg _) (by positivity)
    _ = 40 * (k : ℝ) := by ring

theorem norm_complexJet_parameter_envelope
    {k τ t σ s : ℕ} {β z : ℂ}
    (hk : 1 ≤ k) (hβ : ‖β‖ ≤ 4)
    (hτ : τ ≤ 1000 * k) (ht : t ≤ 2 * k)
    (hσ : σ ≤ 110 * k) (hs : s ≤ 20 * k) (hz : ‖z‖ ≤ 2) :
    ‖complexJet β τ t σ ((s : ℂ) * z)‖ ≤
      (1008 * (k : ℝ)) ^ (1110 * k + 1) * Real.exp (240 * (k : ℝ) ^ 2) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := norm_complexJet_le (σ := σ) hβ hτ ht
    (show (1 : ℝ) ≤ 40 * k by linarith) (norm_scaled_node_le hs hz)
  have hB : ((1000 * k : ℕ) : ℝ) + 4 * ((2 * k : ℕ) : ℝ) = 1008 * (k : ℝ) := by
    push_cast
    ring
  have hE : 3 * ((2 * k : ℕ) : ℝ) * (40 * (k : ℝ)) = 240 * (k : ℝ) ^ 2 := by
    push_cast
    ring
  rw [hB, hE] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hp := power_envelope (T := 1000 * k) (S := 110 * k)
    (show (0 : ℝ) ≤ 40 * k by positivity)
    (show (40 : ℝ) * k ≤ 1008 * k by linarith)
    (show (1 : ℝ) ≤ 1008 * k by linarith) hσ
  simpa only [show 1000 * k + 110 * k + 1 = 1110 * k + 1 by omega] using hp

theorem norm_complexJet_sub_parameter_envelope
    {k τ t σ s : ℕ} {β γ z : ℂ} {ε : ℝ}
    (hk : 1 ≤ k) (hβ : ‖β‖ ≤ 4) (hγ : ‖γ‖ ≤ 4)
    (hτ : τ ≤ 1000 * k) (ht : t ≤ 2 * k)
    (hσ : σ ≤ 110 * k) (hs : s ≤ 20 * k) (hz : ‖z‖ ≤ 2)
    (hδ : ‖β - γ‖ ≤ ε) :
    ‖complexJet β τ t σ ((s : ℂ) * z) - complexJet γ τ t σ ((s : ℂ) * z)‖ ≤
      ε * ((1008 * (k : ℝ)) ^ (1110 * k + 1) * Real.exp (240 * (k : ℝ) ^ 2)) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hε : 0 ≤ ε := (norm_nonneg _).trans hδ
  have h := norm_complexJet_sub_le (σ := σ) hβ hγ hτ ht
    (show (1 : ℝ) ≤ 40 * k by linarith) (norm_scaled_node_le hs hz)
  have hB : ((1000 * k : ℕ) : ℝ) + 4 * ((2 * k : ℕ) : ℝ) = 1008 * (k : ℝ) := by
    push_cast
    ring
  have hE : 3 * ((2 * k : ℕ) : ℝ) * (40 * (k : ℝ)) = 240 * (k : ℝ) ^ 2 := by
    push_cast
    ring
  rw [hB, hE] at h
  have hp : (σ : ℝ) * (40 * (k : ℝ)) ^ (1000 * k) * (1008 * (k : ℝ)) ^ σ ≤
      (1008 * (k : ℝ)) ^ (1110 * k + 1) := by
    have hp := scaled_power_envelope (T := 1000 * k) (S := 110 * k)
      (show (0 : ℝ) ≤ 40 * k by positivity)
      (show (40 : ℝ) * k ≤ 1008 * k by linarith)
      (show (1 : ℝ) ≤ 1008 * k by linarith) hσ
      (show ((110 * k : ℕ) : ℝ) ≤ 1008 * k by push_cast; linarith)
    simpa only [show 1000 * k + 110 * k + 1 = 1110 * k + 1 by omega] using hp
  calc
    _ ≤ ‖β - γ‖ *
        ((σ : ℝ) * (40 * (k : ℝ)) ^ (1000 * k) * (1008 * (k : ℝ)) ^ σ) *
          Real.exp (240 * (k : ℝ) ^ 2) := by simpa only [mul_assoc] using h
    _ ≤ ε * ((1008 * (k : ℝ)) ^ (1110 * k + 1)) * Real.exp (240 * (k : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hδ hp (by positivity) hε) (Real.exp_pos _).le
    _ = _ := by ring

theorem iteratedDeriv_parameter_bound
    {k τ t σ s : ℕ} {z : ℂ}
    (hk : 300 ≤ k) (hτ : τ ≤ 1000 * k) (ht : t ≤ 2 * k)
    (hσ : σ ≤ 110 * k) (hs : s ≤ 20 * k) (hz : ‖z‖ ≤ 2) :
    ‖iteratedDeriv σ (monomialExponential τ t) ((s : ℂ) * z)‖ ≤
      Real.exp (400 * (k : ℝ) ^ 2) := by
  rw [iteratedDeriv_monomialExponential]
  exact (norm_complexJet_parameter_envelope (by omega)
    (norm_theta_le_three.trans (by norm_num)) hτ ht hσ hs hz).trans
    (P6_98.Parameters.common_growth_le_exp hk)

theorem rationalJet_error_le
    {k τ t σ s n : ℕ} {j : ℤ} {ε : ℝ}
    (hk : 300 ≤ k) (hτ : τ ≤ 1000 * k) (ht : t ≤ 2 * k)
    (hσ : σ ≤ 110 * k) (hs : s ≤ 20 * k)
    (hβ : ‖(j : ℂ) / (n : ℂ)‖ ≤ 4)
    (hδ : ‖(j : ℂ) / (n : ℂ) - (theta : ℂ)‖ ≤ ε) :
    ‖(P6_98.rationalJet n j τ t σ s : ℂ) -
        iteratedDeriv σ (monomialExponential τ t) (s : ℂ)‖ ≤
      ε * Real.exp (400 * (k : ℝ) ^ 2) := by
  rw [← complexJet_rat_node, iteratedDeriv_monomialExponential]
  have hε : 0 ≤ ε := (norm_nonneg _).trans hδ
  have h := norm_complexJet_sub_parameter_envelope (z := 1) (by omega) hβ
    (norm_theta_le_three.trans (by norm_num)) hτ ht hσ hs (by norm_num) hδ
  simp only [mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (P6_98.Parameters.common_growth_le_exp hk) hε)

theorem rationalJet_normalized_error_le
    {k τ t σ s n : ℕ} {j : ℤ} {ε : ℝ}
    (hk : 300 ≤ k) (hτ : τ ≤ 1000 * k) (ht : t ≤ 2 * k)
    (hσ : σ ≤ 110 * k) (hs : s ≤ 20 * k) (hε : 0 < ε)
    (hβ : ‖(j : ℂ) / (n : ℂ)‖ ≤ 4)
    (hδ : ‖(j : ℂ) / (n : ℂ) - (theta : ℂ)‖ ≤ ε) :
    ‖((P6_98.rationalJet n j τ t σ s : ℂ) -
        iteratedDeriv σ (monomialExponential τ t) (s : ℂ)) / (ε : ℂ)‖ ≤
      Real.exp (400 * (k : ℝ) ^ 2) := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  apply (div_le_iff₀ hε).mpr
  simpa only [mul_comm] using rationalJet_error_le hk hτ ht hσ hs hβ hδ

end P6_98.Jets

namespace P6_98

open Filter Finset Metric Asymptotics
open scoped Topology

/-- An entrywise bound gives a factorial determinant bound. -/
theorem norm_det_le_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (C : ℝ) (hA : ∀ i j, ‖A i j‖ ≤ C) :
    ‖A.det‖ ≤ (Nat.factorial (Fintype.card ι) : ℝ) * C ^ Fintype.card ι := by
  simpa only [IsAbsoluteValue.toAbsoluteValue_apply, nsmul_eq_mul] using
    (Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) hA)

/-- The determinant of a matrix of analytic entries is analytic. -/
theorem analyticAt_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℂ → Matrix ι ι ℂ} {z : ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) z) :
    AnalyticAt ℂ (fun w ↦ (A w).det) z := by
  simp_rw [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun e _ ↦ ?_
  exact analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ ↦ hA (e i) i)

/-- Positive analytic order implies the little-o estimate used by Schwarz. -/
theorem isLittleO_pow_of_order {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    {n : ℕ} (horder : (n + 1 : ℕ) ≤ analyticOrderAt f 0) :
    f =o[𝓝 0] (fun z : ℂ ↦ ‖z‖ ^ n) := by
  obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt hf).mp horder
  have hgO : g =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℂ)) :=
    hg.continuousAt.tendsto.isBigO_one ℂ
  have hp : (fun z : ℂ ↦ z ^ (n + 1) * g z) =o[𝓝 0]
      (fun z : ℂ ↦ z ^ n) := by
    simpa only [mul_one] using
      (Asymptotics.isLittleO_pow_pow (𝕜 := ℂ) (Nat.lt_succ_self n)).mul_isBigO hgO
  have hp' : f =o[𝓝 0] (fun z : ℂ ↦ z ^ n) :=
    hp.congr' (by
      filter_upwards [hfg] with z hz
      simpa only [sub_zero, smul_eq_mul] using hz.symm) (EventuallyEq.refl _ _)
  simpa only [norm_pow] using hp'.norm_right

/-- Schwarz's estimate in the form needed for interpolation determinants. -/
theorem norm_one_le_div_pow_of_order {f : ℂ → ℂ} {R B : ℝ} {d : ℕ}
    (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (ha : AnalyticAt ℂ f 0)
    (hbound : ∀ z : ℂ, ‖z‖ < R → ‖f z‖ ≤ B)
    (horder : (d : ℕ∞) ≤ analyticOrderAt f 0) :
    ‖f 1‖ ≤ B / R ^ d := by
  cases d with
  | zero => simpa using hbound 1 (by simpa using hR)
  | succ n =>
    have hz : f 0 = 0 := by
      exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp horder 0
        (Nat.zero_lt_succ n)
    have hsmall : (fun z : ℂ ↦ f z - f 0) =o[𝓝 0]
        (fun z : ℂ ↦ ‖z - 0‖ ^ n) := by
      simpa only [hz, sub_zero] using isLittleO_pow_of_order ha horder
    have hmaps : Set.MapsTo f (ball 0 R) (closedBall (f 0) B) := by
      intro z hzR
      simpa only [mem_closedBall, hz, dist_zero_right] using
        hbound z (by simpa only [mem_ball, dist_zero_right] using hzR)
    have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hf hmaps hsmall
      (show (1 : ℂ) ∈ ball 0 R by simpa using hR)
    simpa only [hz, dist_zero_right, norm_one, one_div, one_mul, inv_pow, div_eq_mul_inv] using h

/-- Apply the scalar Schwarz estimate to a determinant. -/
theorem norm_det_one_le_of_order {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℂ → Matrix ι ι ℂ} {R C : ℝ} {d : ℕ}
    (hR : 1 < R)
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ A z i j) (ball 0 R))
    (hbound : ∀ z : ℂ, ‖z‖ < R → ∀ i j, ‖A z i j‖ ≤ C)
    (horder : (d : ℕ∞) ≤ analyticOrderAt (fun z ↦ (A z).det) 0) :
    ‖(A 1).det‖ ≤
      ((Nat.factorial (Fintype.card ι) : ℝ) * C ^ Fintype.card ι) / R ^ d := by
  have hzero : (0 : ℂ) ∈ ball 0 R := by simp only [mem_ball, dist_self]; linarith
  apply norm_one_le_div_pow_of_order hR
    (fun z hz ↦ (analyticAt_det (fun i j ↦ hA i j z hz)).differentiableAt.differentiableWithinAt)
    (analyticAt_det (fun i j ↦ hA i j 0 hzero))
  · intro z hz
    exact norm_det_le_uniform (A z) C (hbound z hz)
  · exact horder

/-- A perturbation multiplied by a large power stays small on the chosen disk. -/
theorem norm_scaled_perturbation_entry {L : ℕ} {R C : ℝ} {ε : ℂ}
    (_hR : 0 ≤ R) (_hC : 0 ≤ C) (hε : ‖ε‖ * R ^ L ≤ 1)
    {z a b : ℂ} (hz : ‖z‖ ≤ R) (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) :
    ‖a + ε * z ^ L * b‖ ≤ 2 * C := by
  have hpow : ‖z‖ ^ L ≤ R ^ L := pow_le_pow_left₀ (norm_nonneg z) hz L
  have hscale : ‖ε‖ * ‖z‖ ^ L ≤ 1 :=
    (mul_le_mul_of_nonneg_left hpow (norm_nonneg ε)).trans hε
  calc
    ‖a + ε * z ^ L * b‖ ≤ ‖a‖ + ‖ε * z ^ L * b‖ := norm_add_le _ _
    _ = ‖a‖ + (‖ε‖ * ‖z‖ ^ L) * ‖b‖ := by rw [norm_mul, norm_mul, norm_pow]
    _ ≤ C + 1 * C := add_le_add ha (mul_le_mul hscale hb (norm_nonneg b) (by norm_num))
    _ = 2 * C := by ring

/-- The determinant bound for a perturbation lifted to degree `L`. -/
theorem norm_det_perturbation_one_le_of_order
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℂ → Matrix ι ι ℂ} (B : Matrix ι ι ℂ) {R C : ℝ} {ε : ℂ} {L d : ℕ}
    (hR : 1 < R) (hC : 0 ≤ C) (hε : ‖ε‖ * R ^ L ≤ 1)
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ A z i j) (ball 0 R))
    (hboundA : ∀ z : ℂ, ‖z‖ < R → ∀ i j, ‖A z i j‖ ≤ C)
    (hboundB : ∀ i j, ‖B i j‖ ≤ C)
    (horder : (d : ℕ∞) ≤ analyticOrderAt
      (fun z ↦ Matrix.det (Matrix.of <| fun i j ↦ A z i j + ε * z ^ L * B i j)) 0) :
    ‖Matrix.det (Matrix.of <| fun i j ↦ A 1 i j + ε * B i j)‖ ≤
      ((Nat.factorial (Fintype.card ι) : ℝ) * (2 * C) ^ Fintype.card ι) / R ^ d := by
  have h := norm_det_one_le_of_order hR
    (A := fun z ↦ Matrix.of <| fun i j ↦ A z i j + ε * z ^ L * B i j)
    (C := 2 * C) (d := d) ?_ ?_ horder
  · simpa only [one_pow, mul_one] using h
  · intro i j z hz
    exact (hA i j z hz).add (by fun_prop)
  · intro z hz i j
    exact norm_scaled_perturbation_entry (by linarith) hC hε hz.le
      (hboundA z hz i j) (hboundB i j)

/-- Repetitions confined to degrees at least the cardinality cannot lower the
sum below the triangular number. -/
theorem triangular_le_sum_of_injective_below
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ)
    (hinj : ∀ i j, f i < Fintype.card ι → f j < Fintype.card ι → f i = f j → i = j) :
    Fintype.card ι * (Fintype.card ι - 1) / 2 ≤ ∑ i, f i := by
  classical
  let L := Fintype.card ι
  let s : Finset ι := univ.filter (fun i ↦ f i < L)
  have hs : ∀ i ∈ s, f i < L := by
    intro i hi
    exact (mem_filter.mp hi).2
  have hsub : s.image f ⊆ range L := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (hs i hi)
  have hdef : (∑ i, (L - f i)) ≤ ∑ j ∈ range L, (L - j) := by
    calc
      (∑ i, (L - f i)) = ∑ i ∈ s, (L - f i) := by
        unfold s
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases hi : f i < L
        · simp [hi]
        · simp [hi, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hi)]
      _ = ∑ j ∈ s.image f, (L - j) := by
        rw [sum_image]
        intro i hi j hj hij
        exact hinj i j (hs i hi) (hs j hj) hij
      _ ≤ ∑ j ∈ range L, (L - j) := sum_le_sum_of_subset hsub
  have htotal : L * L ≤ (∑ i, f i) + ∑ i, (L - f i) := by
    calc
      L * L = ∑ _i : ι, L := by simp [L]
      _ ≤ ∑ i, (f i + (L - f i)) := sum_le_sum (fun i _ ↦ (by omega))
      _ = (∑ i, f i) + ∑ i, (L - f i) := sum_add_distrib
  have hid : (∑ j ∈ range L, j) + (∑ j ∈ range L, (L - j)) = L * L := by
    rw [← sum_add_distrib]
    calc
      (∑ j ∈ range L, (j + (L - j))) = ∑ _j ∈ range L, L := by
        apply sum_congr rfl
        intro j hj
        exact Nat.add_sub_of_le (mem_range.mp hj).le
      _ = L * L := by simp
  rw [sum_range_id] at hid
  change L * (L - 1) / 2 ≤ ∑ i, f i
  omega

/-- Finite sums preserve any common lower bound for analytic order. -/
theorem le_order_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {d : ℕ∞}
    (hf : ∀ i ∈ s, d ≤ analyticOrderAt (f i) 0) :
    d ≤ analyticOrderAt (fun z ↦ ∑ i ∈ s, f i z) 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [sum_empty]
    rw [analyticOrderAt_eq_top.mpr (Eventually.of_forall (fun _ ↦ rfl))]
    exact le_top
  | @insert i s hi ih =>
    have hleft := hf i (mem_insert_self i s)
    have hright := ih (fun j hj ↦ hf j (mem_insert_of_mem hj))
    have h := (le_min hleft hright).trans
      (le_analyticOrderAt_add (f := f i) (g := fun z ↦ ∑ j ∈ s, f j z))
    have heq : (fun z ↦ ∑ j ∈ insert i s, f j z) =
        f i + (fun z ↦ ∑ j ∈ s, f j z) := by
      funext z
      simp only [sum_insert hi, Pi.add_apply]
    rw [heq]
    exact h

/-- Expand a determinant using multilinearity in every row. -/
theorem det_row_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (c : ι → κ → ι → ℂ) :
    Matrix.det (Matrix.of <| fun i j ↦ ∑ k, c i k j) =
      ∑ r : ι → κ, Matrix.det (Matrix.of <| fun i j ↦ c i (r i) j) := by
  have h := (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap.map_sum c
  change Matrix.detRowAlternating (fun i ↦ ∑ k, c i k) =
    ∑ r : ι → κ, Matrix.detRowAlternating (fun i ↦ c i (r i)) at h
  calc
    Matrix.det (Matrix.of <| fun i j ↦ ∑ k, c i k j) =
        Matrix.detRowAlternating (fun i ↦ ∑ k, c i k) := by
      unfold Matrix.det
      congr 1
      funext i j
      simp only [Matrix.of_apply, Finset.sum_apply]
    _ = ∑ r : ι → κ, Matrix.detRowAlternating (fun i ↦ c i (r i)) := h
    _ = _ := by
      apply sum_congr rfl
      intro r _
      unfold Matrix.det
      congr 1

/-- Powers and constants can be factored simultaneously out of all rows. -/
theorem det_monomial_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℕ) (c : ι → ℂ) (A : Matrix ι ι ℂ) (z : ℂ) :
    Matrix.det (Matrix.of <| fun i j ↦ z ^ k i * c i * A i j) =
      z ^ (∑ i, k i) * (∏ i, c i) * A.det := by
  rw [Matrix.det_mul_column, prod_mul_distrib, prod_pow_eq_pow_sum]

/-- Factoring row powers gives an analytic-order lower bound. -/
theorem le_order_det_monomial_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℕ) (c : ι → ℂ) (A : ℂ → Matrix ι ι ℂ) {d : ℕ}
    (hA : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) 0)
    (hd : d ≤ ∑ i, k i) :
    (d : ℕ∞) ≤ analyticOrderAt
      (fun z ↦ Matrix.det (Matrix.of <| fun i j ↦ z ^ k i * c i * A z i j)) 0 := by
  have ha : AnalyticAt ℂ
      (fun z ↦ Matrix.det (Matrix.of <| fun i j ↦ z ^ k i * c i * A z i j)) 0 := by
    apply analyticAt_det
    intro i j
    exact ((analyticAt_id.pow (k i)).mul analyticAt_const).mul (hA i j)
  apply (natCast_le_analyticOrderAt ha).mpr
  refine ⟨fun z ↦ z ^ ((∑ i, k i) - d) * (∏ i, c i) * (A z).det, ?_, ?_⟩
  · exact ((analyticAt_id.pow _).mul analyticAt_const).mul (analyticAt_det hA)
  · apply Eventually.of_forall
    intro z
    rw [det_monomial_rows]
    simp only [sub_zero, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hd]

/-- A matrix whose low-degree coefficients have rank one has the required
triangular order of vanishing. -/
theorem triangular_le_order_det_jet
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ℕ → ι → ℂ) (R : ℂ → Matrix ι ι ℂ)
    (hR : ∀ i j, AnalyticAt ℂ (fun z ↦ R z i j) 0) :
    (Fintype.card ι * (Fintype.card ι - 1) / 2 : ℕ) ≤
      analyticOrderAt (fun z ↦ Matrix.det (Matrix.of <| fun i j ↦
        (∑ n : Fin (Fintype.card ι), z ^ n.val * u n.val i * v n.val j) +
          z ^ Fintype.card ι * R z i j)) 0 := by
  classical
  let L := Fintype.card ι
  let c (n : Fin (L + 1)) (i : ι) : ℂ := if n.val < L then u n.val i else 1
  let b (n : Fin (L + 1)) (i j : ι) (z : ℂ) : ℂ :=
    if n.val < L then v n.val j else R z i j
  have hb (n : Fin (L + 1)) (i j : ι) : AnalyticAt ℂ (b n i j) 0 := by
    dsimp [b]
    split_ifs
    · exact analyticAt_const
    · exact hR i j
  have hexpand (z : ℂ) : Matrix.det (Matrix.of <| fun i j ↦
      (∑ n : Fin L, z ^ n.val * u n.val i * v n.val j) + z ^ L * R z i j) =
      ∑ r : ι → Fin (L + 1), Matrix.det (Matrix.of <| fun i j ↦ z ^ (r i).val * c (r i) i * b (r i) i j z) := by
    rw [← det_row_sum (fun i (n : Fin (L + 1)) j ↦ z ^ n.val * c n i * b n i j z)]
    congr 1
    funext i j
    simp only [Matrix.of_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [c, b, Fin.val_castSucc, Fin.val_last, lt_self_iff_false, if_false, mul_one]
    congr 1
    apply sum_congr rfl
    intro n _
    simp only [n.is_lt, if_true]
  have hterm (r : ι → Fin (L + 1)) :
      (L * (L - 1) / 2 : ℕ) ≤ analyticOrderAt (fun z ↦ Matrix.det (Matrix.of <| fun i j ↦ z ^ (r i).val * c (r i) i * b (r i) i j z)) 0 := by
    by_cases hbad : ∃ i j : ι, i ≠ j ∧ r i = r j ∧ (r i).val < L
    · obtain ⟨i, j, hij, hr, hlow⟩ := hbad
      have hzero (z : ℂ) : Matrix.det (Matrix.of <| fun i j ↦ z ^ (r i).val * c (r i) i * b (r i) i j z) = 0 := by
        have hfac := det_monomial_rows (fun i ↦ (r i).val) (fun i ↦ c (r i) i)
          (Matrix.of fun i j ↦ b (r i) i j z) z
        simp only [Matrix.of_apply] at hfac
        rw [hfac]
        have hdet : Matrix.det (Matrix.of <| fun i j ↦ b (r i) i j z) = 0 := by
          apply Matrix.det_zero_of_row_eq hij
          funext a
          simp only [Matrix.of_apply, b, ← hr, hlow, if_true]
        rw [hdet, mul_zero]
      rw [analyticOrderAt_eq_top.mpr (Eventually.of_forall hzero)]
      exact le_top
    · apply le_order_det_monomial_rows (fun i ↦ (r i).val) (fun i ↦ c (r i) i)
        (fun z ↦ Matrix.of <| fun i j ↦ b (r i) i j z) (fun i j ↦ hb (r i) i j)
      apply triangular_le_sum_of_injective_below
      intro i j hi _ heq
      by_contra hij
      exact hbad ⟨i, j, hij, Fin.ext heq, hi⟩
  have hsum := le_order_sum univ _ (fun r _ ↦ hterm r)
  rw [← analyticOrderAt_congr (Eventually.of_forall hexpand)] at hsum
  exact hsum

/-- Successive derivatives remain analytic at the center. -/
theorem analyticAt_iteratedDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (n : ℕ) : AnalyticAt ℂ (iteratedDeriv n f) z := by
  simpa only [iteratedDeriv_eq_iterate] using hf.iterated_deriv n

/-- Differentiation lowers a known vanishing order by at most its order. -/
theorem le_order_iteratedDeriv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    {L σ : ℕ} (horder : (L : ℕ∞) ≤ analyticOrderAt f 0) :
    ((L - σ : ℕ) : ℕ∞) ≤ analyticOrderAt (iteratedDeriv σ f) 0 := by
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (analyticAt_iteratedDeriv hf σ)).mpr
  intro i hi
  have his : i + σ < L := by omega
  have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mp horder (i + σ) his
  simpa only [iteratedDeriv_eq_iterate, Function.iterate_add_apply] using hz

/-- The Taylor polynomial is expressed with a shared sequence of coefficients. -/
noncomputable def analyticJet (f : ℂ → ℂ) (L : ℕ) (z : ℂ) : ℂ :=
  ∑ n : Fin L, z ^ n.val * (iteratedDeriv n.val f 0 / (n.val.factorial : ℂ))

theorem analyticAt_analyticJet (f : ℂ → ℂ) (L : ℕ) (z : ℂ) :
    AnalyticAt ℂ (analyticJet f L) z := by
  unfold analyticJet
  exact Finset.analyticAt_fun_sum _ fun n _ ↦
    (analyticAt_id.pow n.val).mul analyticAt_const

/-- Taylor subtraction leaves an error of the chosen order. -/
theorem le_order_sub_analyticJet {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (L : ℕ) :
    (L : ℕ∞) ≤ analyticOrderAt (fun z ↦ f z - analyticJet f L z) 0 := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_eventuallyEq_sum_add_pow_mul L
  apply (natCast_le_analyticOrderAt (hf.sub (analyticAt_analyticJet f L 0))).mpr
  refine ⟨g, hg, ?_⟩
  filter_upwards [hfg] with z hz
  have hpoly : analyticJet f L z =
      ∑ n ∈ range L, (z ^ n / (n.factorial : ℂ)) • iteratedDeriv n f 0 := by
    unfold analyticJet
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ z ^ n * (iteratedDeriv n f 0 / (n.factorial : ℂ)))]
    apply sum_congr rfl
    intro n _
    simp only [smul_eq_mul]
    ring
  change f z - analyticJet f L z = (z - 0) ^ L • g z
  rw [hpoly, hz]
  simp only [sub_zero, add_sub_cancel_left]

/-- Scaling and multiplying by a power restores the order lost by differentiation. -/
theorem exists_weighted_factor {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (L σ : ℕ) (ζ : ℂ)
    (horder : ((L - σ : ℕ) : ℕ∞) ≤ analyticOrderAt g 0) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q 0 ∧
      ∀ᶠ z in 𝓝 0, z ^ σ * g (z * ζ) = z ^ L * q z := by
  by_cases hσ : σ ≤ L
  · obtain ⟨h, hh, heq⟩ := (natCast_le_analyticOrderAt hg).mp horder
    refine ⟨fun z ↦ ζ ^ (L - σ) * h (z * ζ), ?_, ?_⟩
    · exact analyticAt_const.mul ((show AnalyticAt ℂ h ((0 : ℂ) * ζ) by simpa using hh).comp (f := fun z : ℂ ↦ z * ζ) (x := 0) (by fun_prop))
    · have ht : Tendsto (fun z : ℂ ↦ z * ζ) (𝓝 0) (𝓝 0) := by
        simpa only [zero_mul] using (show Continuous (fun z : ℂ ↦ z * ζ) by fun_prop).tendsto (0 : ℂ)
      filter_upwards [ht.eventually heq] with z hz
      simp only [sub_zero, smul_eq_mul] at hz
      rw [hz, mul_pow]
      rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hσ]
      ring
  · refine ⟨fun z ↦ z ^ (σ - L) * g (z * ζ), ?_, ?_⟩
    · exact (analyticAt_id.pow _).mul ((show AnalyticAt ℂ g ((0 : ℂ) * ζ) by simpa using hg).comp (f := fun z : ℂ ↦ z * ζ) (x := 0) (by fun_prop))
    · apply Eventually.of_forall
      intro z
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : L ≤ σ)]

/-- The weighted derivative of a monomial has a common power in every column. -/
theorem weighted_iteratedDeriv_monomial (n σ : ℕ) (ζ z c : ℂ) :
    z ^ σ * iteratedDeriv σ (fun w : ℂ ↦ w ^ n * c) (z * ζ) =
      z ^ n * c * ((n.descFactorial σ : ℂ) * ζ ^ (n - σ)) := by
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_pow]
  by_cases hn : σ ≤ n
  · rw [mul_pow]
    have hp : z ^ σ * z ^ (n - σ) = z ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hn]
    calc
      z ^ σ * (↑(n.descFactorial σ) * (z ^ (n - σ) * ζ ^ (n - σ)) * c) =
          (z ^ σ * z ^ (n - σ)) * c * (↑(n.descFactorial σ) * ζ ^ (n - σ)) := by ring
      _ = _ := by rw [hp]
  · have hzero : n.descFactorial σ = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp only [hzero, Nat.cast_zero, zero_mul, mul_zero]

/-- A weighted derivative of the Taylor polynomial is a rank-one coefficient sum. -/
theorem weighted_iteratedDeriv_analyticJet (f : ℂ → ℂ) (L σ : ℕ) (ζ z : ℂ) :
    z ^ σ * iteratedDeriv σ (analyticJet f L) (z * ζ) =
      ∑ n : Fin L, z ^ n.val * (iteratedDeriv n.val f 0 / (n.val.factorial : ℂ)) *
        ((n.val.descFactorial σ : ℂ) * ζ ^ (n.val - σ)) := by
  unfold analyticJet
  rw [iteratedDeriv_fun_sum (fun n _ ↦ by fun_prop), mul_sum]
  apply sum_congr rfl
  intro n _
  exact weighted_iteratedDeriv_monomial n.val σ ζ z _

/-- Weighted derivative evaluations have the common low-degree coefficient form. -/
theorem weighted_iteratedDeriv_jet {f : ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (L σ : ℕ) (ζ : ℂ) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q 0 ∧ ∀ᶠ z in 𝓝 0,
      z ^ σ * iteratedDeriv σ f (z * ζ) =
        (∑ n : Fin L, z ^ n.val * (iteratedDeriv n.val f 0 / (n.val.factorial : ℂ)) *
          ((n.val.descFactorial σ : ℂ) * ζ ^ (n.val - σ))) + z ^ L * q z := by
  let g : ℂ → ℂ := fun z ↦ f z - analyticJet f L z
  have hg (z : ℂ) : AnalyticAt ℂ g z := (hf z).sub (analyticAt_analyticJet f L z)
  have hgo : (L : ℕ∞) ≤ analyticOrderAt g 0 := le_order_sub_analyticJet (hf 0) L
  obtain ⟨q, hq, hqeq⟩ := exists_weighted_factor (analyticAt_iteratedDeriv (hg 0) σ)
    L σ ζ (le_order_iteratedDeriv (hg 0) hgo)
  refine ⟨q, hq, ?_⟩
  filter_upwards [hqeq] with z hz
  have hdiff : iteratedDeriv σ g (z * ζ) =
      iteratedDeriv σ f (z * ζ) - iteratedDeriv σ (analyticJet f L) (z * ζ) := by
    exact iteratedDeriv_fun_sub (hf (z * ζ)).contDiffAt
      (analyticAt_analyticJet f L (z * ζ)).contDiffAt
  rw [hdiff] at hz
  rw [← weighted_iteratedDeriv_analyticJet]
  rw [mul_sub] at hz
  exact sub_eq_iff_eq_add'.mp hz

/-- Derivative interpolation determinants retain triangular vanishing after a
perturbation is lifted to the matrix dimension. -/
theorem interpolation_det_order
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ℂ → ℂ) (hφ : ∀ i z, AnalyticAt ℂ (φ i) z)
    (σ : ι → ℕ) (ζ : ι → ℂ) (B : Matrix ι ι ℂ) (ε : ℂ) :
    ((Fintype.card ι * (Fintype.card ι - 1) / 2 - ∑ j, σ j : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z ↦ Matrix.det (Matrix.of <| fun i j ↦
        iteratedDeriv (σ j) (φ i) (z * ζ j) + ε * z ^ Fintype.card ι * B i j)) 0 := by
  classical
  let L := Fintype.card ι
  let F : ℂ → Matrix ι ι ℂ := fun z ↦ Matrix.of <| fun i j ↦
    iteratedDeriv (σ j) (φ i) (z * ζ j) + ε * z ^ L * B i j
  let W : ℂ → Matrix ι ι ℂ := fun z ↦ Matrix.of <| fun i j ↦ z ^ σ j * F z i j
  choose q hq hqeq using (fun i j ↦ weighted_iteratedDeriv_jet (hφ i) L (σ j) (ζ j))
  let R : ℂ → Matrix ι ι ℂ := fun z ↦ Matrix.of <| fun i j ↦ q i j z + ε * z ^ σ j * B i j
  have hR : ∀ i j, AnalyticAt ℂ (fun z ↦ R z i j) 0 := by
    intro i j
    exact (hq i j).add (by fun_prop)
  let u : ℕ → ι → ℂ := fun n i ↦ iteratedDeriv n (φ i) 0 / (n.factorial : ℂ)
  let v : ℕ → ι → ℂ := fun n j ↦ (n.descFactorial (σ j) : ℂ) * ζ j ^ (n - σ j)
  have hjet : (fun z ↦ (W z).det) =ᶠ[𝓝 0]
      (fun z ↦ Matrix.det (Matrix.of <| fun i j ↦
        (∑ n : Fin L, z ^ n.val * u n.val i * v n.val j) + z ^ L * R z i j)) := by
    have hall := Filter.eventually_all.mpr (fun i ↦
      Filter.eventually_all.mpr (fun j ↦ hqeq i j))
    filter_upwards [hall] with z hz
    congr 1
    funext i j
    dsimp [W, F, R, u, v]
    rw [mul_add, hz i j]
    ring
  have hweighted : (L * (L - 1) / 2 : ℕ) ≤ analyticOrderAt (fun z ↦ (W z).det) 0 := by
    rw [analyticOrderAt_congr hjet]
    exact triangular_le_order_det_jet u v R hR
  have hF : AnalyticAt ℂ (fun z ↦ (F z).det) 0 := by
    apply analyticAt_det
    intro i j
    have hcomp := (analyticAt_iteratedDeriv (hφ i (0 * ζ j)) (σ j)).comp (f := fun z : ℂ ↦ z * ζ j) (x := 0)
      (show AnalyticAt ℂ (fun z : ℂ ↦ z * ζ j) 0 by fun_prop)
    exact hcomp.add (by fun_prop)
  have hfactor (z : ℂ) : (W z).det = z ^ (∑ j, σ j) * (F z).det := by
    simpa only [W, prod_pow_eq_pow_sum] using
      Matrix.det_mul_row (fun j ↦ z ^ σ j) (F z)
  have hpow : analyticOrderAt (fun z : ℂ ↦ z ^ (∑ j, σ j)) 0 = (∑ j, σ j : ℕ) := by
    have heq : (id : ℂ → ℂ) ^ (∑ j, σ j) = (fun z : ℂ ↦ z ^ (∑ j, σ j)) := by
      funext z
      simp only [Pi.pow_apply, id_eq]
    rw [← heq, analyticOrderAt_pow analyticAt_id]
    simp only [analyticOrderAt_id, nsmul_eq_mul, mul_one]
  rw [analyticOrderAt_congr (Eventually.of_forall hfactor)] at hweighted
  change (L * (L - 1) / 2 : ℕ) ≤
    analyticOrderAt ((fun z : ℂ ↦ z ^ (∑ j, σ j)) * (fun z ↦ (F z).det)) 0 at hweighted
  rw [analyticOrderAt_mul (show AnalyticAt ℂ (fun z : ℂ ↦ z ^ (∑ j, σ j)) 0 by fun_prop) hF, hpow] at hweighted
  change ((L * (L - 1) / 2 - ∑ j, σ j : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z ↦ (F z).det) 0
  rw [ENat.natCast_sub]
  exact tsub_le_iff_right.mpr (by simpa only [add_comm] using hweighted)

/-- A norm-form interpolation determinant bound with no nonvanishing assumption. -/
theorem interpolation_det_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ℂ → ℂ) (hφ : ∀ i z, AnalyticAt ℂ (φ i) z)
    (σ : ι → ℕ) (ζ : ι → ℂ) (B : Matrix ι ι ℂ) {ε : ℂ} {R C : ℝ}
    (hR : 1 < R) (hC : 0 ≤ C) (hε : ‖ε‖ * R ^ Fintype.card ι ≤ 1)
    (hbound : ∀ z : ℂ, ‖z‖ < R → ∀ i j,
      ‖iteratedDeriv (σ j) (φ i) (z * ζ j)‖ ≤ C)
    (hB : ∀ i j, ‖B i j‖ ≤ C) :
    ‖Matrix.det (Matrix.of <| fun i j ↦ iteratedDeriv (σ j) (φ i) (ζ j) + ε * B i j)‖ ≤
      ((Nat.factorial (Fintype.card ι) : ℝ) * (2 * C) ^ Fintype.card ι) /
        R ^ (Fintype.card ι * (Fintype.card ι - 1) / 2 - ∑ j, σ j) := by
  have h := norm_det_perturbation_one_le_of_order B hR hC hε
    (A := fun z ↦ Matrix.of <| fun i j ↦ iteratedDeriv (σ j) (φ i) (z * ζ j)) ?_ hbound hB
    (interpolation_det_order φ hφ σ ζ B ε)
  · simpa only [one_mul, Matrix.of_apply] using h
  · intro i j z _
    exact (analyticAt_iteratedDeriv (hφ i (z * ζ j)) (σ j)).comp (f := fun w : ℂ ↦ w * ζ j) (x := z)
      (show AnalyticAt ℂ (fun w : ℂ ↦ w * ζ j) z by fun_prop)

end P6_98

/-!
Exponential form of the interpolation determinant estimate

The factorial and radius-two power bound is converted to the scalar form used
by the parameter contradiction. All natural subtraction and division are
justified explicitly, including the parity of the triangular exponent.
-/


namespace P6_98

open scoped BigOperators

theorem derivative_sum_le_triangular {L S q : ℕ}
    (hq : q ≤ L * S) (hS : 2 * S ≤ L - 1) : q ≤ L * (L - 1) / 2 := by
  apply hq.trans
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < (2 : ℕ))).mpr
  have h := Nat.mul_le_mul_left L hS
  nlinarith only [h]

theorem triangular_sub_cast {L q : ℕ} (hL : 0 < L) (hq : q ≤ L * (L - 1) / 2) :
    ((L * (L - 1) / 2 - q : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 - q := by
  rw [Nat.cast_sub hq,
    Nat.cast_div (Nat.two_dvd_mul_sub_one L) (by norm_num : (2 : ℝ) ≠ 0),
    Nat.cast_mul, Nat.cast_sub (show 1 ≤ L by omega)]
  norm_num

/-- The raw determinant bound implies the convenient exponential envelope. -/
theorem factorial_exp_div_pow_le {L S q : ℕ} (hL : 0 < L)
    (hq : q ≤ L * S) (hS : 2 * S ≤ L - 1) (M : ℝ) :
    ((L.factorial : ℝ) * (2 * Real.exp M) ^ L) /
        (2 : ℝ) ^ (L * (L - 1) / 2 - q) ≤
      Real.exp ((L : ℝ) * (-(L : ℝ) / 2 * Real.log 2 + M +
        (S : ℝ) * Real.log 2 + Real.log (4 * (L : ℝ)))) := by
  let d := L * (L - 1) / 2 - q
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hfac : (L.factorial : ℝ) ≤ (L : ℝ) ^ L := by
    exact_mod_cast Nat.factorial_le_pow L
  have hqtri := derivative_sum_le_triangular hq hS
  have hd : (d : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 - q :=
    triangular_sub_cast hL hqtri
  have heqL : Real.exp ((L : ℝ) * Real.log (L : ℝ)) = (L : ℝ) ^ L := by
    rw [Real.exp_nat_mul, Real.exp_log hL0]
  have heqM : Real.exp ((L : ℝ) * (Real.log 2 + M)) = (2 * Real.exp M) ^ L := by
    rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have heqd : Real.exp ((d : ℝ) * Real.log 2) = (2 : ℝ) ^ d := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hlog : Real.log (4 * (L : ℝ)) = 2 * Real.log 2 + Real.log (L : ℝ) := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hL0.ne',
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hqR : (q : ℝ) ≤ (L : ℝ) * (S : ℝ) := by exact_mod_cast hq
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hprod := mul_le_mul_of_nonneg_right hqR hlog2
  have hLlog : (0 : ℝ) ≤ (L : ℝ) * Real.log 2 := mul_nonneg hL0.le hlog2
  calc
    ((L.factorial : ℝ) * (2 * Real.exp M) ^ L) / (2 : ℝ) ^ d ≤
        ((L : ℝ) ^ L * (2 * Real.exp M) ^ L) / (2 : ℝ) ^ d := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfac (by positivity)) (by positivity)
    _ = Real.exp ((L : ℝ) * Real.log (L : ℝ) +
        (L : ℝ) * (Real.log 2 + M) - (d : ℝ) * Real.log 2) := by
      rw [Real.exp_sub, Real.exp_add, heqL, heqM, heqd]
    _ ≤ Real.exp ((L : ℝ) * (-(L : ℝ) / 2 * Real.log 2 + M +
        (S : ℝ) * Real.log 2 + Real.log (4 * (L : ℝ)))) := by
      apply Real.exp_le_exp.mpr
      rw [hd, hlog]
      nlinarith only [hprod, hLlog]

/-- The analytic interpolation estimate in the exact scalar form used by the
parameter contradiction. -/
theorem interpolation_det_exp_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ℂ → ℂ) (hφ : ∀ i z, AnalyticAt ℂ (φ i) z)
    (σ : ι → ℕ) (ζ : ι → ℂ) (B : Matrix ι ι ℂ) {ε : ℂ} (M : ℝ) (S : ℕ)
    (hL : 0 < Fintype.card ι) (hσ : ∀ i, σ i ≤ S)
    (hS : 2 * S ≤ Fintype.card ι - 1)
    (hε : ‖ε‖ * (2 : ℝ) ^ Fintype.card ι ≤ 1)
    (hbound : ∀ z : ℂ, ‖z‖ < 2 → ∀ i j,
      ‖iteratedDeriv (σ j) (φ i) (z * ζ j)‖ ≤ Real.exp M)
    (hB : ∀ i j, ‖B i j‖ ≤ Real.exp M) :
    ‖Matrix.det (Matrix.of <| fun i j =>
      iteratedDeriv (σ j) (φ i) (ζ j) + ε * B i j)‖ ≤
      Real.exp ((Fintype.card ι : ℝ) *
        (-(Fintype.card ι : ℝ) / 2 * Real.log 2 + M +
          (S : ℝ) * Real.log 2 + Real.log (4 * (Fintype.card ι : ℝ)))) := by
  have hsum : ∑ i, σ i ≤ Fintype.card ι * S := by
    calc
      ∑ i, σ i ≤ ∑ _ : ι, S := Finset.sum_le_sum (fun i _ => hσ i)
      _ = Fintype.card ι * S := by simp
  exact (interpolation_det_bound φ hφ σ ζ B
    (by norm_num : (1 : ℝ) < 2) (Real.exp_nonneg M) hε hbound hB).trans
      (factorial_exp_div_pow_le hL hsum hS M)

end P6_98

namespace P6_98.Rank

open Polynomial Finset

theorem eval_twistIter_X_pow {K : Type*} [Field K] [CharZero K]
    (c x : K) (τ σ : ℕ) :
    (P6_98.Zero.twistIter c σ (X ^ τ)).eval x =
      ∑ u ∈ range (σ + 1),
        (σ.choose u : K) * (τ.descFactorial u : K) * x ^ (τ - u) * c ^ (σ - u) := by
  rw [P6_98.Zero.twistIter_eq_sum, eval_finsetSum]
  simp only [eval_smul, iterate_derivative_X_pow_eq_smul, eval_pow, eval_X, smul_eq_mul]
  rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  apply sum_congr rfl
  intro u hu
  have huσ : u ≤ σ := by simpa only [mem_range, Nat.lt_succ_iff] using hu
  rw [Nat.sub_sub_self huσ, Nat.choose_symm huσ]
  ring

theorem rationalJet_eq_twist (n : ℕ) (j : ℤ) (τ t σ s : ℕ) :
    P6_98.rationalJet n j τ t σ s =
      (P6_98.Zero.twistIter ((t : ℚ) * ((j : ℚ) / (n : ℚ))) σ (X ^ τ)).eval (s : ℚ) *
        (10 : ℚ) ^ (t * s) := by
  rw [eval_twistIter_X_pow, sum_mul]
  unfold P6_98.rationalJet
  apply sum_congr rfl
  intro u hu
  simp only [div_eq_mul_inv]
  ring

def coefficientPolynomial {T U : ℕ}
    (v : Fin (T + 1) × Fin (U + 1) → ℚ) (t : Fin (U + 1)) : ℚ[X] :=
  ∑ τ : Fin (T + 1), v (τ, t) • X ^ τ.val

theorem coefficientPolynomial_natDegree {T U : ℕ}
    (v : Fin (T + 1) × Fin (U + 1) → ℚ) (t : Fin (U + 1)) :
    (coefficientPolynomial v t).natDegree ≤ T := by
  unfold coefficientPolynomial
  apply natDegree_sum_le_of_forall_le
  intro τ hτ
  exact (natDegree_smul_le _ _).trans (by simpa using Nat.le_of_lt_succ τ.isLt)

theorem coefficientPolynomial_coeff {T U : ℕ}
    (v : Fin (T + 1) × Fin (U + 1) → ℚ)
    (t : Fin (U + 1)) (τ : Fin (T + 1)) :
    (coefficientPolynomial v t).coeff τ.val = v (τ, t) := by
  simp only [coefficientPolynomial, finsetSum_coeff, coeff_smul, coeff_X_pow, smul_eq_mul]
  rw [sum_eq_single τ]
  · simp
  · intro b hb hbτ
    have hval : τ.val ≠ b.val := by
      intro h
      exact hbτ (Fin.ext h.symm)
    simp [hval]
  · simp

theorem grouped_jet_equation {T U : ℕ} (n : ℕ) (j : ℤ)
    (v : Fin (T + 1) × Fin (U + 1) → ℚ) (σ s : ℕ) :
    (∑ t : Fin (U + 1),
      (P6_98.Zero.twistIter ((t.val : ℚ) * ((j : ℚ) / (n : ℚ))) σ
        (coefficientPolynomial v t)).eval (s : ℚ) * (10 : ℚ) ^ (t.val * s)) =
      ∑ i : Fin (T + 1) × Fin (U + 1),
        P6_98.rationalJet n j i.1.val i.2.val σ s * v i := by
  simp_rw [rationalJet_eq_twist]
  simp only [coefficientPolynomial, map_sum, map_smul, eval_finsetSum, eval_smul,
    smul_eq_mul, sum_mul, Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro τ hτ
  apply sum_congr rfl
  intro t ht
  ring

def jetRectangle (n : ℕ) (j : ℤ) (T U S V : ℕ) :
    Matrix (Fin (S + 1) × Fin (V + 1)) (Fin (T + 1) × Fin (U + 1)) ℚ :=
  fun row col => P6_98.rationalJet n j col.1.val col.2.val row.1.val row.2.val

theorem jetRectangle_kernel_trivial (n : ℕ) (j : ℤ) (T U S V : ℕ)
    (hβ : (j : ℚ) / (n : ℚ) ≠ 0) (hUS : U ≤ S)
    (hsize : (T + V + 1) * (U + 1) < (S + 1) * (V + 1))
    (v : Fin (T + 1) × Fin (U + 1) → ℚ)
    (hv : ∀ row, ∑ col, jetRectangle n j T U S V row col * v col = 0) :
    v = 0 := by
  let c : Fin (U + 1) → ℚ := fun t => (t.val : ℚ) * ((j : ℚ) / (n : ℚ))
  let x : Fin (V + 1) → ℚ := fun s => (s.val : ℚ)
  let y : Fin (V + 1) → Fin (U + 1) → ℚ :=
    fun s t => (10 : ℚ) ^ (t.val * s.val)
  have hc : Function.Injective c := by
    intro a b hab
    apply Fin.ext
    have hab' : (a.val : ℚ) = (b.val : ℚ) := mul_right_cancel₀ hβ hab
    exact_mod_cast hab'
  have hx : Function.Injective x := by
    intro a b hab
    apply Fin.ext
    change (a.val : ℚ) = (b.val : ℚ) at hab
    exact_mod_cast hab
  have hy : ∀ s t, y s t ≠ 0 := by
    intro s t
    exact pow_ne_zero _ (by norm_num)
  have hT : ∀ t, (coefficientPolynomial v t).natDegree ≤ T :=
    coefficientPolynomial_natDegree v
  have hz : ∀ s, ∀ u < S + 1,
      ∑ t, (P6_98.Zero.twistIter (c t) u (coefficientPolynomial v t)).eval (x s) * y s t = 0 := by
    intro s u hu
    change (∑ t : Fin (U + 1),
      (P6_98.Zero.twistIter ((t.val : ℚ) * ((j : ℚ) / (n : ℚ))) u
        (coefficientPolynomial v t)).eval (s.val : ℚ) * (10 : ℚ) ^ (t.val * s.val)) = 0
    rw [grouped_jet_equation]
    exact hv (⟨u, hu⟩, s)
  have hzero := P6_98.Zero.zero_estimate c (coefficientPolynomial v) hc x hx y hy
    (S + 1) T (by omega) hT
    (by simpa only [Nat.add_assoc, Nat.mul_comm] using hsize) hz
  funext i
  have hcoeff := congrArg (fun p : ℚ[X] => p.coeff i.1.val) (hzero i.2)
  simpa only [coefficientPolynomial_coeff, coeff_zero, Pi.zero_apply] using hcoeff

theorem exists_nonsingular_jetMatrix (n : ℕ) (j : ℤ) (T U S V : ℕ)
    (hβ : (j : ℚ) / (n : ℚ) ≠ 0) (hUS : U ≤ S)
    (hsize : (T + V + 1) * (U + 1) < (S + 1) * (V + 1)) :
    ∃ select : (Fin (T + 1) × Fin (U + 1)) → (Fin (S + 1) × Fin (V + 1)),
      Function.Injective select ∧
      (P6_98.rationalJetMatrix n j
        (fun i : Fin (T + 1) × Fin (U + 1) => i.1.val)
        (fun i : Fin (T + 1) × Fin (U + 1) => i.2.val)
        (fun i => (select i).1.val) (fun i => (select i).2.val)).det ≠ 0 := by
  exact P6_98.exists_injective_nonzero_minor_of_kernel (jetRectangle n j T U S V)
    (jetRectangle_kernel_trivial n j T U S V hβ hUS hsize)

theorem exists_nonsingular_parameter_jetMatrix (n : ℕ) (j : ℤ) (k : ℕ)
    (hk : 300 ≤ k) (hβ : (j : ℚ) / (n : ℚ) ≠ 0) :
    ∃ select : (Fin (1000 * k + 1) × Fin (2 * k + 1)) →
        (Fin (110 * k + 1) × Fin (20 * k + 1)),
      Function.Injective select ∧
      (P6_98.rationalJetMatrix n j
        (fun i : Fin (1000 * k + 1) × Fin (2 * k + 1) => i.1.val)
        (fun i : Fin (1000 * k + 1) × Fin (2 * k + 1) => i.2.val)
        (fun i => (select i).1.val) (fun i => (select i).2.val)).det ≠ 0 := by
  apply exists_nonsingular_jetMatrix n j (1000 * k) (2 * k) (110 * k) (20 * k) hβ
    (by omega)
  exact P6_98.Parameters.multiplicity_condition hk

end P6_98.Rank

namespace P6_98

/-- The rational interpolation matrix satisfies the exponential upper bound. -/
theorem rationalJetMatrix_det_upper_exp
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (hk : 300 ≤ k) (n : ℕ) (j : ℤ) (τ t σ s : ι → ℕ)
    (hcard : Fintype.card ι = Parameters.dimension k)
    (hτ : ∀ i, τ i ≤ 1000 * k) (ht : ∀ i, t i ≤ 2 * k)
    (hσ : ∀ i, σ i ≤ 110 * k) (hs : ∀ i, s i ≤ 20 * k)
    (ε : ℝ) (hε : 0 < ε) (hradius : ε * (2 : ℝ) ^ Fintype.card ι ≤ 1)
    (hβ : ‖(j : ℂ) / (n : ℂ)‖ ≤ 4)
    (hδ : ‖(j : ℂ) / (n : ℂ) - (Jets.theta : ℂ)‖ ≤ ε) :
    |((rationalJetMatrix n j τ t σ s).det : ℝ)| ≤
      Real.exp ((Parameters.dimension k : ℝ) *
        (-(Parameters.dimension k : ℝ) / 2 * Real.log 2 +
          400 * (k : ℝ) ^ 2 + (Parameters.derivativeBound k : ℝ) * Real.log 2 +
          Real.log (4 * (Parameters.dimension k : ℝ)))) := by
  let φ : ι → ℂ → ℂ := fun i ↦ Jets.monomialExponential (τ i) (t i)
  let B : Matrix ι ι ℂ := Matrix.of fun i a ↦
    ((rationalJet n j (τ i) (t i) (σ a) (s a) : ℂ) -
      iteratedDeriv (σ a) (φ i) (s a : ℂ)) / (ε : ℂ)
  have hφ (i : ι) (z : ℂ) : AnalyticAt ℂ (φ i) z := by
    change AnalyticAt ℂ (fun w : ℂ ↦
      w ^ τ i * Complex.exp ((Jets.theta : ℂ) * (t i : ℂ) * w)) z
    fun_prop
  have hL : 0 < Fintype.card ι := by
    rw [hcard]
    exact Parameters.dimension_pos k
  have hS : 2 * Parameters.derivativeBound k ≤ Fintype.card ι - 1 := by
    rw [hcard]
    exact Parameters.two_derivativeBound_le_dimension_sub_one k
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hrad : ‖(ε : ℂ)‖ * (2 : ℝ) ^ Fintype.card ι ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε] using hradius
  have hbound (z : ℂ) (hz : ‖z‖ < 2) (i a : ι) :
      ‖iteratedDeriv (σ a) (φ i) (z * (s a : ℂ))‖ ≤
        Real.exp (400 * (k : ℝ) ^ 2) := by
    simpa only [φ, mul_comm] using Jets.iteratedDeriv_parameter_bound
      hk (hτ i) (ht i) (hσ a) (hs a) hz.le
  have hB (i a : ι) : ‖B i a‖ ≤ Real.exp (400 * (k : ℝ) ^ 2) := by
    exact Jets.rationalJet_normalized_error_le
      hk (hτ i) (ht i) (hσ a) (hs a) hε hβ hδ
  have hu := interpolation_det_exp_bound φ hφ σ (fun a ↦ (s a : ℂ)) B
    (ε := (ε : ℂ)) (400 * (k : ℝ) ^ 2) (Parameters.derivativeBound k)
    hL (fun a ↦ hσ a) hS hrad hbound hB
  have hmatrix : (Matrix.of fun i a ↦
      iteratedDeriv (σ a) (φ i) (s a : ℂ) + (ε : ℂ) * B i a) =
      ((rationalJetMatrix n j τ t σ s).map (fun q : ℚ ↦ (q : ℂ))).transpose := by
    ext i a
    dsimp [B, rationalJetMatrix]
    rw [mul_div_cancel₀ _ hεC]
    ring
  rw [hmatrix, Matrix.det_transpose, ← Rat.cast_det, Complex.norm_ratCast] at hu
  simpa only [hcard] using hu

end P6_98

namespace P6_98

open Finset Matrix

theorem rational_height_norm {n : ℕ} (hn : 0 < n) {j : ℤ}
    (hj : |(j : ℝ)| ≤ 4 * (n : ℝ)) : ‖(j : ℂ) / (n : ℂ)‖ ≤ 4 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
  exact (div_le_iff₀ hnR).mpr (by simpa only [Int.cast_abs] using hj)

theorem small_gap_numerator_ne_zero {n : ℕ} {j : ℤ}
    (hgap : |Real.log 10 - (j : ℝ) / (n : ℝ)| < Real.exp (-(n : ℝ))) : j ≠ 0 := by
  intro hj
  have hε : Real.exp (-(n : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
  rw [hj, Int.cast_zero, zero_div, sub_zero,
    abs_of_pos (lt_trans (by norm_num) Parameters.one_lt_log_ten)] at hgap
  linarith [Parameters.one_lt_log_ten]

theorem complex_gap_le {n : ℕ} {j : ℤ} {ε : ℝ}
    (hgap : |Real.log 10 - (j : ℝ) / (n : ℝ)| ≤ ε) :
    ‖(j : ℂ) / (n : ℂ) - (Jets.theta : ℂ)‖ ≤ ε := by
  have heq : (j : ℂ) / (n : ℂ) - (Jets.theta : ℂ) =
      (((j : ℝ) / (n : ℝ) - Real.log 10 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_intCast,
      Complex.ofReal_natCast, Jets.theta]
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact hgap

theorem rationalJetMatrix_det_lower_exp
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : 0 < n) (j : ℤ) (τ t σ s : ι → ℕ)
    (S : ℕ) (hσ : ∀ i, σ i ≤ S)
    (hdet : (rationalJetMatrix n j τ t σ s).det ≠ 0) :
    Real.exp (-(Fintype.card ι : ℝ) * (S : ℝ) * Real.log (n : ℝ)) ≤
      |((rationalJetMatrix n j τ t σ s).det : ℝ)| := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have heq : Real.exp (-(Fintype.card ι : ℝ) * (S : ℝ) * Real.log (n : ℝ)) =
      ((n : ℝ) ^ (S * Fintype.card ι))⁻¹ := by
    rw [show -(Fintype.card ι : ℝ) * (S : ℝ) * Real.log (n : ℝ) =
      -((S * Fintype.card ι : ℕ) * Real.log (n : ℝ)) by push_cast; ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log hnR]
  rw [heq]
  exact rationalJetMatrix_det_lower_real n hn j τ t σ s S hσ hdet

theorem log_ten_rational_separation :
    ∀ n : ℕ, 10 ^ 9 ≤ n → ∀ j : ℤ, |(j : ℝ)| ≤ 4 * (n : ℝ) →
      Real.exp (-(n : ℝ)) ≤ |Real.log 10 - (j : ℝ) / (n : ℝ)| := by
  classical
  intro n hn j hj
  by_contra hnot
  have hgap : |Real.log 10 - (j : ℝ) / (n : ℝ)| < Real.exp (-(n : ℝ)) :=
    lt_of_not_ge hnot
  have hn0 : 0 < n := by omega
  have hj0 : j ≠ 0 := small_gap_numerator_ne_zero hgap
  have hβ0 : (j : ℚ) / (n : ℚ) ≠ 0 :=
    div_ne_zero (by exact_mod_cast hj0) (by exact_mod_cast hn0.ne')
  let k := Parameters.scale n
  have hk : 300 ≤ k := Parameters.scale_ge_three_hundred hn
  let I := Fin (1000 * k + 1) × Fin (2 * k + 1)
  have hcard : Fintype.card I = Parameters.dimension k := by
    simp [I, Parameters.dimension]
  obtain ⟨select, _, hdet⟩ := Rank.exists_nonsingular_parameter_jetMatrix n j k hk hβ0
  let τ : I → ℕ := fun i => i.1.val
  let t : I → ℕ := fun i => i.2.val
  let σ : I → ℕ := fun i => (select i).1.val
  let s : I → ℕ := fun i => (select i).2.val
  have hτ : ∀ i, τ i ≤ 1000 * k := fun i => Nat.le_of_lt_succ i.1.isLt
  have ht : ∀ i, t i ≤ 2 * k := fun i => Nat.le_of_lt_succ i.2.isLt
  have hσ : ∀ i, σ i ≤ 110 * k := fun i => Nat.le_of_lt_succ (select i).1.isLt
  have hs : ∀ i, s i ≤ 20 * k := fun i => Nat.le_of_lt_succ (select i).2.isLt
  have hnonzero : (rationalJetMatrix n j τ t σ s).det ≠ 0 := hdet
  have hlower := rationalJetMatrix_det_lower_exp n hn0 j τ t σ s
    (Parameters.derivativeBound k) hσ hnonzero
  rw [hcard] at hlower
  have hε : 0 < Real.exp (-(n : ℝ)) := Real.exp_pos _
  have hradius : Real.exp (-(n : ℝ)) * (2 : ℝ) ^ Fintype.card I ≤ 1 := by
    rw [hcard]
    exact (Parameters.error_radius_lt_one hn).le
  have hupper := rationalJetMatrix_det_upper_exp k hk n j τ t σ s hcard
    hτ ht hσ hs (Real.exp (-(n : ℝ))) hε hradius
    (rational_height_norm hn0 hj) (complex_gap_le hgap.le)
  exact Parameters.determinant_bounds_contradiction hk
    (Parameters.log_n_le_scale_div_four hn) hlower hupper

end P6_98

theorem OMA.solution : OMA.R_oeis_a334168_R1.H1 :=
  P6_98.log_ten_rational_separation
