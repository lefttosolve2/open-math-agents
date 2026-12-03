import OMAStatements.S_mse_1526979
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1526979.main := by
  intro n a b ha hb
  have sq8 : ∀ x : ℕ, x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
    intro x
    have hx : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod]
    interval_cases (x % 8) <;> simp
  have h1 := sq8 a
  have h2 := sq8 b
  omega
