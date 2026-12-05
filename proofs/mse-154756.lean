import OMAStatements.S_mse_154756
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_154756.main := by
  have key : ∀ n : ℕ, Nat.fib n ≤ Nat.factorial n ∧ Nat.fib (n + 1) ≤ Nat.factorial (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hf : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      rw [hf, Nat.factorial_succ (k + 1)]
      have hk : Nat.factorial k ≤ Nat.factorial (k + 1) := Nat.factorial_le (by omega)
      have h2 : 2 * Nat.factorial (k + 1) ≤ (k + 1 + 1) * Nat.factorial (k + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      first
      | linarith [ih.1, ih.2]
      | nlinarith [ih.1, ih.2]
  intro n
  exact (key n).1
