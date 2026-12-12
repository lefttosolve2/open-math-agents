import OMAStatements.S_mse_712707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_712707.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ ((3 : ℝ) / 2) (k + 1)]
    ring
