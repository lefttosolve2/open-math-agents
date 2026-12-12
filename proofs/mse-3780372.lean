import OMAStatements.S_mse_3780372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3780372.main := by
  intro a _
  have step : ∀ (p k : ℕ) [Fact p.Prime], 561 = k * (p - 1) + 1 → (p : ℤ) ∣ a ^ 561 - a := by
    intro p k _ hk
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    by_cases ha : (a : ZMod p) = 0
    · rw [ha]
      simp
    · rw [hk, pow_succ, pow_mul', ZMod.pow_card_sub_one_eq_one ha, one_pow, one_mul, sub_self]
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h3 := step 3 280 (by norm_num)
  have h11 := step 11 56 (by norm_num)
  have h17 := step 17 35 (by norm_num)
  simp only [Nat.cast_ofNat] at h3 h11 h17
  have h : (561 : ℤ) ∣ a ^ 561 - a := by
    rw [show (561 : ℤ) = 3 * 11 * 17 by norm_num]
    exact IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
      (IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)) h3 h11) h17
  exact (Int.modEq_of_dvd h).symm
