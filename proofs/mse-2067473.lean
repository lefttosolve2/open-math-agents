import OMAStatements.S_mse_2067473
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2067473.main := by
  intro x hx
  rw [← Real.log_div (by linarith : (0 : ℝ) < x + 1).ne' hx.ne']
  have hne : (x + 1) / x ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hx.ne']
    intro h
    linarith
  have h := Real.log_lt_sub_one_of_pos (div_pos (by linarith) hx) hne
  have e : (x + 1) / x - 1 = 1 / x := by
    rw [add_div, div_self hx.ne']
    ring
  linarith
