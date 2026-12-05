import OMAStatements.S_arxiv_2108_11612
import Mathlib

/-!
Write the Gaussian integral with the density, use that the integrand is even to reduce to the
positive half line, and apply the Mathlib formula for the integral of x ^ q * exp (-b * x ^ p),
with p = 2 and b = 1 / 2. The rest is arithmetic with powers of 2 and square roots.
-/

open MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_11612.main := by
  intro q hq
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t : ℝ => (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
      * Real.exp (-(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) * t ^ q := ⟨_, rfl⟩
  have hA : (∫ x, |x| ^ q ∂gaussianReal 0 1) = ∫ x, gaussianPDFReal 0 1 x • |x| ^ q :=
    integral_gaussianReal_eq_integral_smul one_ne_zero
  have hB : (∫ x, gaussianPDFReal 0 1 x • |x| ^ q) = ∫ x : ℝ, g |x| := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [hg]
    show (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
        * Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) * |x| ^ q
      = (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
        * Real.exp (-(|x| - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) * |x| ^ q
    rw [sub_zero, sub_zero, sq_abs]
  have hD : (∫ x in Ioi (0 : ℝ), g x)
      = ∫ x in Ioi (0 : ℝ), (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
          * (x ^ q * Real.exp (-(1 / 2) * x ^ (2 : ℝ))) := by
    rw [hg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    show (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
        * Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) * x ^ q
      = (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
        * (x ^ q * Real.exp (-(1 / 2) * x ^ (2 : ℝ)))
    have he : -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) = -(1 / 2) * x ^ (2 : ℝ) := by
      rw [Real.rpow_two, sub_zero, NNReal.coe_one]
      ring
    rw [he]
    ring
  have hF := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q) (b := 1 / 2)
    (by norm_num) (by linarith) (by norm_num)
  have h2 : (1 / 2 : ℝ) ^ (-(q + 1) / 2) = 2 ^ (q / 2) * Real.sqrt 2 := by
    rw [show -(q + 1) / 2 = -((q + 1) / 2) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div,
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
      show (q + 1) / 2 = q / 2 + 1 / 2 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow]
  have h3 : Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)) = Real.sqrt 2 * Real.sqrt Real.pi := by
    rw [NNReal.coe_one, mul_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h4 : (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * Real.sqrt 2 * Real.sqrt Real.pi = 1 := by
    rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hs2 hsp)]
  rw [hA, hB, integral_comp_abs (f := g), hD, integral_const_mul, hF, h2, h3,
    div_mul_eq_mul_div, eq_div_iff hsp]
  linear_combination (2 ^ (q / 2) * Real.Gamma ((q + 1) / 2)) * h4
