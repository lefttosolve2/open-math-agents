import OMAStatements.S_mse_1143190
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1143190.main := by
  intro n hn
  rw [show n ^ 2 + 4 * n + 3 = (n + 1) * (n + 3) by ring]
  exact Nat.not_prime_mul (by omega) (by omega)
