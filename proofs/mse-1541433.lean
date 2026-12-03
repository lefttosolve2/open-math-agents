import OMAStatements.S_mse_1541433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1541433.main := by
  intro a h n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, pow_succ]
    first | linarith | nlinarith [ih]
