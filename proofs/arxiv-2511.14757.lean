import OMAStatements.S_arxiv_2511_14757
import Mathlib

/-!
The logarithm of the Gaussian density is a constant plus `-(1/c) * ‖z - y‖ ^ 2` with
`c = 2 η (1 - s)`, whose gradient at `x` is `-(2/c) • (x - y)`; multiplying by `η` gives
`(1 - s)⁻¹ • (y - x)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_14757.main := by
  intro d η s hη hs x y p
  have hs' : 0 < 1 - s := by linarith
  have hC : 0 < (2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hη) hs') _
  have hfun : (fun z => Real.log (p z)) = fun z =>
      Real.log ((2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2)) +
        -(2 * η * (1 - s))⁻¹ * ‖z - y‖ ^ 2 := by
    funext z
    simp only [p]
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hG : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) =>
      Real.log ((2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2)) +
        -(2 * η * (1 - s))⁻¹ * ‖z - y‖ ^ 2)
      (-(2 * η * (1 - s))⁻¹ • (2 • (innerSL ℝ (x - y)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) x :=
    ((((hasFDerivAt_id x).sub_const y).norm_sq).const_mul (-(2 * η * (1 - s))⁻¹)).const_add _
  have hgrad : HasGradientAt (fun z => Real.log (p z))
      (-(2 * (2 * η * (1 - s))⁻¹) • (x - y)) x := by
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    refine hG.congr_fderiv ?_
    ext h
    simp
    ring
  rw [hgrad.gradient, smul_smul, ← neg_sub y x, smul_neg, ← neg_smul]
  congr 1
  simp only [mul_inv]
  linear_combination (1 - s)⁻¹ * (mul_inv_cancel₀ hη.ne')
