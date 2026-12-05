import OMAStatements.S_mse_2384312
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2384312.main := by
  intro n
  have d : ∀ m : ℕ, (∀ a : ZMod m, a ^ 30 - a ^ 14 - a ^ 18 + a ^ 2 = 0) → (m : ℤ) ∣ n ^ 30 - n ^ 14 - n ^ 18 + n ^ 2 := by
    intro m hm
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    push_cast
    exact hm _
  have h2 : (2 : ℤ) ∣ n ^ 30 - n ^ 14 - n ^ 18 + n ^ 2 := by exact_mod_cast d 2 (by decide)
  have h3 : (3 : ℤ) ∣ n ^ 30 - n ^ 14 - n ^ 18 + n ^ 2 := by exact_mod_cast d 3 (by decide)
  have h5 : (5 : ℤ) ∣ n ^ 30 - n ^ 14 - n ^ 18 + n ^ 2 := by exact_mod_cast d 5 (by decide)
  have h7 : (7 : ℤ) ∣ n ^ 30 - n ^ 14 - n ^ 18 + n ^ 2 := by exact_mod_cast d 7 (by decide)
  have h13 : (13 : ℤ) ∣ n ^ 30 - n ^ 14 - n ^ 18 + n ^ 2 := by exact_mod_cast d 13 (by decide)
  have h17 : (17 : ℤ) ∣ n ^ 30 - n ^ 14 - n ^ 18 + n ^ 2 := by exact_mod_cast d 17 (by decide)
  rw [show (46410 : ℤ) = 2 * 3 * 5 * 7 * 13 * 17 by norm_num]
  exact IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
    (IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
      (IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
        (IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
          (IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)) h2 h3) h5) h7) h13) h17
