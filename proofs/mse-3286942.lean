import OMAStatements.S_mse_3286942
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3286942.main := by
  intro a b c ha hb hc h
  rw [Real.cos_pi_div_three] at h
  rw [div_add_div _ _ (show (0 : ℝ) < a + c by linarith).ne' (show (0 : ℝ) < b + c by linarith).ne',
    div_eq_div_iff (by positivity) (show (0 : ℝ) < a + b + c by linarith).ne']
  linear_combination (-1 : ℝ) * h
