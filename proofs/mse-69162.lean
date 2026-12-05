import OMAStatements.S_mse_69162
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_69162.main := by
  have key : ∀ n : ℕ, (∏ i ∈ Finset.Icc 1 n, (2 * i - 1)) * (2 ^ n * Nat.factorial n) = Nat.factorial (2 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega), show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n), Nat.factorial_succ n, ← ih]
      ring
  intro n
  rw [← key n, Nat.mul_div_cancel _ (by positivity)]
