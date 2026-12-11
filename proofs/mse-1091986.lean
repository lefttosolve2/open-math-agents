import OMAStatements.S_mse_1091986
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1091986.main := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ, Nat.factorial_succ (m + 1)]
    nlinarith [ih, Nat.factorial_pos (m + 1)]
