import OMAStatements.S_mo_389937
import Mathlib

/-! Almost everywhere `exp (-2 t x) ≤ exp (-2 t γ)`, so the integral is at most
`exp (-2 t γ) * μ univ = (exp (-γ t) * ‖u 0 - p‖) ^ 2`; then take square roots. -/

theorem OMA.solution : type_of% @OMA.S_mo_389937.main := by
  intro H _ _ u p μ _ γ _ hae hμ hint t ht
  have he : Real.exp (-2 * t * γ) = Real.exp (-γ * t) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hb : ∫ x : ℝ, Real.exp (-2 * t * x) ∂μ ≤ ∫ _ : ℝ, Real.exp (-2 * t * γ) ∂μ := by
    refine MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
      (MeasureTheory.integrable_const _) ?_
    filter_upwards [hae] with x hx
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hx)])
  have h1 : ‖u t - p‖ ^ 2 ≤ (Real.exp (-γ * t) * ‖u 0 - p‖) ^ 2 := by
    rw [hint t ht]
    refine hb.trans (le_of_eq ?_)
    rw [MeasureTheory.integral_const, hμ, smul_eq_mul, he]
    ring
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) h1
