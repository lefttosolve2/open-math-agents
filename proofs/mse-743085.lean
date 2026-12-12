import OMAStatements.S_mse_743085
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_743085.main := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.factorial_succ (k + 1)]
    have hpos := Nat.factorial_pos (k + 1)
    generalize Nat.factorial (k + 1) = F at *
    rw [show (k + 1 + 1) * F = (k + 1) * F + F by ring]
    generalize (k + 1) * F = G
    omega
