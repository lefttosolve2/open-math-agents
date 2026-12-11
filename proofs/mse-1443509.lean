import OMAStatements.S_mse_1443509
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1443509.main := by
  intro n _
  have key : ∀ m : ℕ, 9 * ∑ i ∈ Finset.range m, (10 : ℕ) ^ i + 1 = 10 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      first | omega | linarith
  have h1 := key n
  have h2 := key (2 * n)
  have h3 : (10 : ℕ) ^ (2 * n) = (10 ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h3, ← h1] at h2
  nlinarith [h2]
