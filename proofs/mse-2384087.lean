import OMAStatements.S_mse_2384087
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2384087.main := by
  intro p hp h3
  have e : ∀ (m : ℕ) (x : ZMod m), x ^ 6 = 1 → ∀ n : ℕ, x ^ n = x ^ (n % 6) := by
    intro m x hm n
    conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, hm, one_pow, one_mul]
  have h7 := e 43 7 (by decide) p
  have h6 := e 43 6 (by decide) p
  have hp2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have h5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hmod : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have hz : (((7 : ℤ) ^ p - 6 ^ p - 1 : ℤ) : ZMod 43) = 0 := by
    push_cast
    rw [h7, h6]
    rcases hmod with h | h <;> rw [h] <;> decide
  have h8 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 43).mp hz
  exact_mod_cast h8
