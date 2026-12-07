import OMAStatements.S_mse_430988
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_430988.main := by
  intro f hf hf0
  rw [ContinuousAt, hf0]
  apply squeeze_zero_norm (a := fun x : ℝ => x ^ 2)
  · intro x
    show ‖f x‖ ≤ x ^ 2
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hf0, norm_zero]
      positivity
    · rw [hf x hx, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg x),
        abs_of_pos (by positivity : (0 : ℝ) < 1 + Real.sin (1 / x) ^ 2)]
      exact div_le_self (sq_nonneg x) (le_add_of_nonneg_right (sq_nonneg _))
  · have hc : Continuous (fun x : ℝ => x ^ 2) := continuous_pow 2
    simpa using hc.tendsto 0
