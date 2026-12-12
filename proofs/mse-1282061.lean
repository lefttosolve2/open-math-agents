import OMAStatements.S_mse_1282061
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1282061.main := by
  intro a h0 h n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [h n, ih]
    norm_num
