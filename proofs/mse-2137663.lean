import OMAStatements.S_mse_2137663
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2137663.main := by
  intro m n r hmn
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.choose_succ_succ' m r]
    omega
  | succ n hmn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.choose_succ_succ' (n + 1) r]
    have h1 := Nat.choose_le_choose (r + 1) (show m ≤ n + 1 by omega)
    omega
