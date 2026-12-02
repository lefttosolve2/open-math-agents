import OMAStatements.S_mse_1801667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1801667.main := by
  intro a b h
  have e : ∀ (m : ℕ) (x : ZMod m), x ^ 6 = 1 → ∀ n : ℕ, x ^ n = x ^ (n % 6) := by
    intro m x hm n
    conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, hm, one_pow, one_mul]
  have e9 := e 9 2 (by decide)
  have e7 := e 7 2 (by decide)
  have h9 : (((2 : ℤ) ^ b - 2 ^ a : ℤ) : ZMod 9) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr (by exact_mod_cast h)
  push_cast at h9
  rw [e9 b, e9 a] at h9
  have key : ∀ i : ℕ, i < 6 → ∀ j : ℕ, j < 6 → (2 : ZMod 9) ^ i - 2 ^ j = 0 → (2 : ZMod 7) ^ i - 2 ^ j = 0 := by decide
  have h7 := key (b % 6) (Nat.mod_lt _ (by norm_num)) (a % 6) (Nat.mod_lt _ (by norm_num)) h9
  have h7' : (((2 : ℤ) ^ b - 2 ^ a : ℤ) : ZMod 7) = 0 := by
    push_cast
    rw [e7 b, e7 a]
    exact h7
  have h8 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h7'
  exact_mod_cast h8
