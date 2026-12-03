import OMAStatements.S_arxiv_2108_11612

namespace OMA.X_arxiv_2108_11612

open MeasureTheory ProbabilityTheory Real Set

private lemma gaussian_abs_moment (q : ℝ) (hq : 1 ≤ q) :
    (∫ x, |x| ^ q ∂gaussianReal 0 1) =
      (2 : ℝ) ^ (q / 2) / sqrt π * Gamma ((q + 1) / 2) := by
  let f (x : ℝ) := x ^ q * exp (-(1/2 : ℝ) * x^2)
  have half :
      (∫ x : ℝ in Ioi 0, f x) =
        (1/2 : ℝ) ^ (-(q+1)/2) * (1/2) * Gamma ((q+1)/2) := by
    simpa only [f,rpow_two] using
      integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q) (b := 1/2)
        (by norm_num) (by linarith) (by norm_num)
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  have density : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x|^q = (sqrt (2*π))⁻¹ * f |x| := by
    intro x
    simp only [gaussianPDFReal_def,NNReal.coe_one,sub_zero,mul_one,smul_eq_mul,f,sq_abs]
    rw [show -(x^2)/2 = -(1/2 : ℝ)*x^2 by ring]
    ring
  simp_rw [density]
  rw [integral_const_mul, integral_comp_abs, half]
  have p : (1/2 : ℝ) ^ (-(q+1)/2) = (2 : ℝ) ^ (q/2) * sqrt 2 := by
    rw [show -(q+1)/2 = -((q+1)/2) by ring, rpow_neg (by norm_num), ← inv_rpow (by norm_num)]
    norm_num only [one_div,inv_inv]
    rw [show (q+1)/2 = q/2+1/2 by ring, rpow_add (by norm_num), sqrt_eq_rpow]
  rw [p, sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  have h2 : sqrt (2 : ℝ) ≠ 0 := by positivity
  have hπ : sqrt π ≠ 0 := by positivity
  field_simp

end OMA.X_arxiv_2108_11612

open OMA.X_arxiv_2108_11612 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_11612.main := gaussian_abs_moment
