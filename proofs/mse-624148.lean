import OMAStatements.S_mse_624148
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_624148.main := by
  intro n
  have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 := succ_mul_catalan_eq_centralBinom n
  have h3 := Nat.succ_mul_centralBinom_succ n
  apply Nat.eq_of_mul_eq_mul_left (show 0 < n + 1 by omega)
  calc (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * Nat.centralBinom (n + 1) := by rw [← h1]
    _ = 2 * (2 * n + 1) * Nat.centralBinom n := h3
    _ = 2 * (2 * n + 1) * ((n + 1) * catalan n) := by rw [h2]
    _ = (n + 1) * ((4 * n + 2) * catalan n) := by ring
