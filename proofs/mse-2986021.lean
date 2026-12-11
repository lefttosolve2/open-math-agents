import OMAStatements.S_mse_2986021
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2986021.main := by
  intro a b h
  have key : ∀ x : ℕ, 3 ^ x % 10 = 3 ^ (x % 4) % 10 := by
    intro x
    have h81 : (3 ^ 4) ^ (x / 4) % 10 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    conv_lhs => rw [← Nat.div_add_mod x 4, pow_add, pow_mul]
    rw [Nat.mul_mod, h81, one_mul, Nat.mod_mod]
  unfold Nat.ModEq at h ⊢
  rw [key a, key b, h]
