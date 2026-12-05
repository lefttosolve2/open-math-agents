import OMAStatements.S_mse_442481
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_442481.main := by
  intro T h0 hs n
  induction n with
  | zero =>
    rw [h0]
    norm_num
  | succ k ih =>
    rw [hs, pow_succ]
    linear_combination 3 * ih
