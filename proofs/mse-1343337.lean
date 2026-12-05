import OMAStatements.S_mse_1343337
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1343337.main := by
  have key : ∀ k : ℕ, 2 ^ (k + 6) ≤ Nat.fib (k + 6) ^ 2 ∧ 2 ^ (k + 7) ≤ Nat.fib (k + 7) ^ 2 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      show 2 ^ (k + 7) ≤ Nat.fib (k + 7) ^ 2 ∧ 2 ^ (k + 8) ≤ Nat.fib (k + 8) ^ 2
      refine ⟨ih.2, ?_⟩
      have hm : Nat.fib (k + 6) ≤ Nat.fib (k + 7) := Nat.fib_mono (by omega)
      have he : Nat.fib (k + 8) = Nat.fib (k + 6) + Nat.fib (k + 7) := Nat.fib_add_two (n := k + 6)
      have h2 : 2 ^ (k + 8) = 2 ^ (k + 6) * 4 := by ring
      rw [he, h2]
      nlinarith [ih.1, Nat.mul_le_mul hm hm, Nat.mul_le_mul_left (Nat.fib (k + 6)) hm]
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  have hk : (2 : ℝ) ^ (k + 6) ≤ (Nat.fib (k + 6) : ℝ) ^ 2 := by exact_mod_cast (key k).1
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (((k + 6 : ℕ) : ℝ) / 2)) 2, ← Real.rpow_mul (x := 2) (by norm_num)]
  have e : ((k + 6 : ℕ) : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((k + 6 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e, Real.rpow_natCast]
  exact hk
