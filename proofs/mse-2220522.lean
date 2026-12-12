import OMAStatements.S_mse_2220522
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2220522.main := by
  intro n A B h1 h2
  have hc : Commute A B := by
    unfold Commute SemiconjBy
    rw [h1, h2]
  have h3 : A ^ 20 * B ^ 20 = 1 := by rw [← hc.mul_pow, h1, one_pow]
  have e : A ^ 22 = A ^ 2 * A ^ 20 := by
    rw [show (22 : ℕ) = 2 + 20 from rfl, pow_add]
  calc A ^ 22 * B ^ 20 = (A ^ 2 * A ^ 20) * B ^ 20 := by rw [e]
    _ = A ^ 2 * (A ^ 20 * B ^ 20) := mul_assoc _ _ _
    _ = A ^ 2 := by rw [h3, mul_one]
