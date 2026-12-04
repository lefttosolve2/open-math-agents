import OMAStatements.S_mse_3503026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3503026.main := by
  intro f h1 h2 hrec n hn
  have key : ∀ m : ℕ, 1 ≤ m → f m ≤ m.factorial ∧ f (m + 1) ≤ (m + 1).factorial := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [h1, h2, Nat.factorial]
    | succ k hk ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec (k + 1) (by omega), Nat.add_sub_cancel]
      have hA := ih.2
      have hB := ih.1
      have e1 : (k + 1 + 1).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
      have e2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      rw [e1]
      nlinarith [Nat.mul_le_mul_left (k + 1) hB, Nat.zero_le (k * (k + 1).factorial)]
  exact (key n hn).1
