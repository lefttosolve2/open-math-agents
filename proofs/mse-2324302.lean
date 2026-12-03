import OMAStatements.S_mse_2324302
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2324302.main := by
  intro U h0 hs n
  induction n with
  | zero => rw [h0]; norm_num
  | succ n ih =>
    rw [hs n, ih]
    ring
