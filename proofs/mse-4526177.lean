import OMAStatements.S_mse_4526177
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4526177.main := by
  intro α
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp := Real.sin_sq_add_cos_sq α
  have hs : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hc : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have key : ∀ N D N' D' : ℝ, N' = N / 2 → D' = D / 2 → N / D = N' / D' := by
    intro N D N' D' e1 e2
    rw [e1, e2]
    ring
  rw [Real.tan_eq_sin_div_cos, div_pow, Real.sin_two_mul, Real.sin_add, Real.cos_add, hs, hc]
  apply key
  · linear_combination ((Real.cos α - Real.sin α) ^ 2 / 4) * h2 + (1 / 2) * hp
  · linear_combination ((Real.cos α + Real.sin α) ^ 2 / 4) * h2 + (1 / 2) * hp
