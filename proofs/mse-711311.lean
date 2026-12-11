import OMAStatements.S_mse_711311
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_711311.main := by
  intro n m
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : (n + k + 1).choose 2 = (n + k).choose 1 + (n + k).choose 2 := Nat.choose_succ_succ (n + k) 1
    have h2 : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
    rw [← add_assoc, h1, ih, h2, Nat.choose_one_right, Nat.choose_one_right]
    ring
