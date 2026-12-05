import OMAStatements.S_mse_664896
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_664896.main := by
  rintro n - ⟨a, ha⟩ ⟨b, hb⟩
  have sq8 : ∀ x : ℕ, x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
    intro x
    have hx : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod]
    generalize x % 8 = r at hx ⊢
    interval_cases r <;> norm_num
  have sq3 : ∀ x : ℕ, x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
    intro x
    have hx : x % 3 < 3 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod]
    generalize x % 3 = r at hx ⊢
    interval_cases r <;> norm_num
  have h1 := sq8 a
  have h2 := sq8 b
  have h3 := sq3 a
  have h4 := sq3 b
  rw [← ha] at h1 h3
  rw [← hb] at h2 h4
  omega
