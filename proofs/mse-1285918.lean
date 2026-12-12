import OMAStatements.S_mse_1285918
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1285918.main := by
  intro a h0 ha n
  induction n with
  | zero =>
    rw [h0, Real.sqrt_lt' (by norm_num)]
    norm_num
  | succ n ih =>
    rw [ha n, Real.sqrt_lt' (by norm_num)]
    nlinarith [ih]
