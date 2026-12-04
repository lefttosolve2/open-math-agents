import OMAStatements.S_mse_2127285
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2127285.main := by
  intro n m h
  have key : ∀ r s : Fin 11, (2 : ZMod 23) ^ (r : ℕ) + 3 ^ (s : ℕ) ≠ 0 := by decide
  obtain ⟨c, hc⟩ := h
  have h' : ((2 ^ n + 3 ^ m : ℕ) : ZMod 23) = 0 := by
    rw [hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  push_cast at h'
  have h2 : (2 : ZMod 23) ^ n = 2 ^ (n % 11) := by
    conv_lhs => rw [← Nat.div_add_mod n 11, pow_add, pow_mul]
    rw [show (2 : ZMod 23) ^ 11 = 1 by decide, one_pow, one_mul]
  have h3 : (3 : ZMod 23) ^ m = 3 ^ (m % 11) := by
    conv_lhs => rw [← Nat.div_add_mod m 11, pow_add, pow_mul]
    rw [show (3 : ZMod 23) ^ 11 = 1 by decide, one_pow, one_mul]
  rw [h2, h3] at h'
  exact key ⟨n % 11, Nat.mod_lt _ (by norm_num)⟩ ⟨m % 11, Nat.mod_lt _ (by norm_num)⟩ h'
