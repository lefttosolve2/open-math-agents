import OMAStatements.S_mse_3924360
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3924360.main := by
  have key : ∀ n : ℕ, (∏ k ∈ Finset.Icc 1 n, (4 * k - 2)) * Nat.factorial n = Nat.factorial (2 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (show 1 ≤ m + 1 by omega), show 4 * (m + 1) - 2 = 4 * m + 2 by omega,
        show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
        Nat.factorial_succ m, ← ih]
      ring
  intro n
  rw [← key n, Nat.mul_div_cancel _ (Nat.factorial_pos n)]
