import OMAStatements.S_mse_2882320
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2882320.main := by
  intro a h0 h n
  induction n with
  | zero => rw [h0]; norm_num
  | succ n ih =>
    rw [h n, ih, pow_succ]
    ring
