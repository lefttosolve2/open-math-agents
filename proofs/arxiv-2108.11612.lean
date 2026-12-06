import OMAStatements.S_arxiv_2108_11612
import Mathlib

open MeasureTheory ProbabilityTheory

namespace P14J6A2108

theorem gauss_abs_moment (q : ℝ) (hq : -1 < q) :
    (∫ x, |x| ^ q ∂gaussianReal 0 1) =
      (2 : ℝ) ^ (q / 2) / Real.sqrt Real.pi * Real.Gamma ((q + 1) / 2) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  set c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ with hc
  have hpt : (∫ x : ℝ, gaussianPDFReal 0 1 x • |x| ^ q) =
      ∫ x : ℝ, (fun y : ℝ => c * (y ^ q * Real.exp (-(1 / 2) * y ^ (2 : ℝ)))) |x| := by
    congr 1
    funext x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, hc, Real.rpow_two,
      sq_abs]
    ring_nf
  rw [hpt, integral_comp_abs (f := fun y : ℝ => c * (y ^ q * Real.exp (-(1 / 2) * y ^ (2 : ℝ)))),
    integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) hq (by norm_num)]
  have h2 : ((1 : ℝ) / 2) ^ (-(q + 1) / 2) = (2 : ℝ) ^ (q / 2) * Real.sqrt 2 := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      show -(-(q + 1) / 2) = q / 2 + 1 / 2 by ring, Real.rpow_add (by norm_num),
      Real.sqrt_eq_rpow]
  rw [h2, hc, Real.sqrt_mul (by norm_num)]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsp : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp

end P14J6A2108

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_11612.main := by
  intro q hq
  exact P14J6A2108.gauss_abs_moment q (by linarith)
