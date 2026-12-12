import OMAStatements.S_mse_4342628
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4342628.main := by
  intro a b hab
  have step : ∀ (m p : ℕ) [NeZero m], p.Prime → (p : ℤ) ∣ (m : ℤ) →
      (∀ x y : ZMod m, (x ^ 6 + y ^ 6 - 1) * (x ^ 6 + y ^ 6 - 2) = 0 ∨ (x ^ 6 = 0 ∧ y ^ 6 = 0)) →
      (m : ℤ) ∣ (a ^ 6 + b ^ 6 - 1) * (a ^ 6 + b ^ 6 - 2) := by
    intro m p _ hp hpm key
    rcases key a b with h | ⟨h1, h2⟩
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by push_cast; exact h)
    · exfalso
      have h1' : (m : ℤ) ∣ a ^ 6 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by push_cast; exact h1)
      have h2' : (m : ℤ) ∣ b ^ 6 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by push_cast; exact h2)
      have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have ha : (p : ℤ) ∣ a := hp'.dvd_of_dvd_pow (hpm.trans h1')
      have hb : (p : ℤ) ∣ b := hp'.dvd_of_dvd_pow (hpm.trans h2')
      exact hp'.not_unit (hab.isUnit_of_dvd' ha hb)
  have h4 := step 4 2 Nat.prime_two (by norm_num) (by decide)
  have h7 := step 7 7 (by norm_num) (by norm_num) (by decide)
  have h9 := step 9 3 (by norm_num) (by norm_num) (by decide)
  simp only [Nat.cast_ofNat] at h4 h7 h9
  rw [show (252 : ℤ) = 4 * 7 * 9 by norm_num]
  exact IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
    (IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)) h4 h7) h9
