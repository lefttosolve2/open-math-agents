import OMAStatements.S_mse_2164454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2164454.main := by
  intro a h0 hs n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [hs, ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring
