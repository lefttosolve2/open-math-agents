import OMAStatements.S_arxiv_2108_11612
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_11612.main := by
  intro q hq
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| ^ q
      = (√(2 * Real.pi))⁻¹ * (|x| ^ q * Real.exp (-(1/2) * |x| ^ (2:ℝ))) := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [Real.rpow_two, sq_abs]
    have : -x ^ 2 / 2 = -(1/2) * x ^ 2 := by ring
    rw [this]
    ring
  have key := integral_comp_abs
    (f := fun t : ℝ => (√(2 * Real.pi))⁻¹ * (t ^ q * Real.exp (-(1/2) * t ^ (2:ℝ))))
  beta_reduce at key
  simp_rw [h1]
  rw [key, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith) (by norm_num)]
  have h2 : (1/2:ℝ) ^ (-(q+1)/2) = 2 ^ (q/2) * √2 := by
    rw [show (1/2:ℝ) = 2⁻¹ by norm_num, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      show -(-(q+1)/2) = q/2 + 1/2 by ring, Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]
  have h3 : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) _
  have h4 : √(2:ℝ) ≠ 0 := by positivity
  have h5 : √Real.pi ≠ 0 := by positivity
  rw [h2, h3]
  field_simp
