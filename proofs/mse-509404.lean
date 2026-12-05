import OMAStatements.S_mse_509404
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_509404.main := by
  intro n
  have hR : ∀ m : ℕ, 2 ^ m * Nat.factorial m * ∏ i ∈ Finset.range m, (2 * i + 1) = Nat.factorial (2 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), ← ih, pow_succ, Nat.factorial_succ k]
      ring
  have hL : Nat.factorial n * ∏ i ∈ Finset.range n, (n + i + 1) = Nat.factorial (2 * n) := by
    have e1 := Finset.prod_range_mul_prod_Ico (fun i => i + 1) (show n ≤ 2 * n by omega)
    have h2n : 2 * n - n = n := by omega
    simp only [Finset.prod_range_add_one_eq_factorial, Finset.prod_Ico_eq_prod_range, h2n] at e1
    exact e1
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n)
  rw [hL, ← hR n]
  ring
