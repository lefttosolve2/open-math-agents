import OMAStatements.S_arxiv_2108_11612

open Set MeasureTheory ProbabilityTheory Real
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_11612.main := by
  intro q hq
  let f : ℝ → ℝ := fun x ↦ x ^ q * exp (-(1 / 2) * x ^ 2)
  have hhalf : (∫ x in Ioi 0, f x) =
      (1 / 2 : ℝ) ^ (-(q + 1) / 2) * (1 / 2) * Gamma ((q + 1) / 2) := by
    simpa only [f, Real.rpow_two] using
      integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
        (by linarith : -1 < q) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hpdf (x : ℝ) : gaussianPDFReal 0 1 x • |x| ^ q = (√(2 * π))⁻¹ * f |x| := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, f, sq_abs]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  simp_rw [hpdf]
  rw [integral_const_mul, integral_comp_abs, hhalf]
  have hpow : (1 / 2 : ℝ) ^ (-(q + 1) / 2) = (2 : ℝ) ^ ((q + 1) / 2) := by
    rw [one_div, ← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  have hsplit : (2 : ℝ) ^ ((q + 1) / 2) = (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (q / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hpow, hsplit, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)]
