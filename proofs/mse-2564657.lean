import OMAStatements.S_mse_2564657
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2564657.main := by
  intro f h0 hs n
  induction n with
  | zero => rw [h0]; norm_num
  | succ n ih =>
    rw [hs, ih, pow_succ]
    ring
