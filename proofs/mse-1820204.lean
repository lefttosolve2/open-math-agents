import OMAStatements.S_mse_1820204
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1820204.main := by
  refine (tendsto_const_nhds (x := Real.exp 1)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (1 : ℝ) < (n : ℝ) + 1 := by linarith
  have hl : Real.log ((n : ℝ) + 1) ≠ 0 := (Real.log_pos hx).ne'
  rw [Real.rpow_def_of_pos (by linarith)]
  congr 1
  field_simp
