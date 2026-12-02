import OMAStatements.S_mse_507975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_507975.main := by
  intro n hn
  have h4 : 4 ≤ n * n := Nat.mul_le_mul hn hn
  have h5 : n * 4 ≤ n * (n * n) := Nat.mul_le_mul_left n h4
  nlinarith [h5]
