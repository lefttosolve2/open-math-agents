import OMAStatements.S_mse_3105110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3105110.main := by
  intro n hn
  rw [← Nat.centralBinom_eq_two_mul_choose]
  exact Nat.centralBinom_lt_four_pow hn.ne'
