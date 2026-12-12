import OMAStatements.S_mse_120649
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_120649.main := by
  intro n _
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h10 : (10 : ZMod 9) = 1 := by decide
  have h4 : (4 : ZMod 9) ^ n = 4 ^ (n % 3) := by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul]
    rw [show (4 : ZMod 9) ^ 3 = 1 by decide, one_pow, one_mul]
  rw [h10, one_pow, h4]
  have key : ∀ r : Fin 3, (1 : ZMod 9) + 3 * 4 ^ (r : ℕ) + 5 = 0 := by decide
  exact key ⟨n % 3, Nat.mod_lt _ (by norm_num)⟩
