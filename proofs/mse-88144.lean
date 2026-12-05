import OMAStatements.S_mse_88144
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_88144.main := by
  intro n k _
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.choose_succ_succ']
    exact Nat.le_add_left _ _
