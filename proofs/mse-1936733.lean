import OMAStatements.S_mse_1936733
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1936733.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have : 5 ∣ (m + 1).factorial := Nat.dvd_factorial (by norm_num) (by omega)
    omega
