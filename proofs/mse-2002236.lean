import OMAStatements.S_mse_2002236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2002236.main := by
  intro f h0 h n
  induction n with
  | zero => rw [h0]; norm_num
  | succ n ih =>
    rw [h, ih, pow_succ]
    first | ring | (field_simp; ring) | field_simp
