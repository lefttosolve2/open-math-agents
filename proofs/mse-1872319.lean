import OMAStatements.S_mse_1872319
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1872319.main := by
  intro x
  have h : (28 : ℕ) ^ 42 % 43 = 1 := by norm_num
  have key : 28 ^ x % 43 = 28 ^ (x % 42) % 43 := by
    conv_lhs => rw [← Nat.div_add_mod x 42, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h]
    simp [Nat.mod_mod]
  rw [key]
  have hlt : x % 42 < 42 := Nat.mod_lt _ (by norm_num)
  generalize x % 42 = r at hlt ⊢
  constructor
  · intro hx
    interval_cases r <;> simp_all
  · intro hr
    subst hr
    norm_num
