import OMAStatements.S_mse_1932519
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1932519.main := by
  intro a h n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih, pow_succ (2 : ℕ) n, pow_mul]
    ring
