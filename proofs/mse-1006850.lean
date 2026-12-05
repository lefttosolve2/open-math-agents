import OMAStatements.S_mse_1006850
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1006850.main := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ k + 1 by omega), ih,
      Finset.sum_Icc_succ_top (show 1 ≤ k + 1 by omega)]
    push_cast
    first | (field_simp; ring) | field_simp
