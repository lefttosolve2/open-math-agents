import OMAStatements.S_mse_947306
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_947306.main := by
  intro n k h
  have key : ∀ (r : Fin 3) (x : ZMod 7), (2 : ZMod 7) ^ (r : ℕ) + 1 ≠ x ^ 3 := by decide
  have h' : ((2 ^ n + 1 : ℕ) : ZMod 7) = ((k ^ 3 : ℕ) : ZMod 7) := by rw [h]
  push_cast at h'
  have h2 : (2 : ZMod 7) ^ n = 2 ^ (n % 3) := by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul]
    rw [show (2 : ZMod 7) ^ 3 = 1 by decide, one_pow, one_mul]
  rw [h2] at h'
  exact key ⟨n % 3, Nat.mod_lt _ (by norm_num)⟩ _ h'
