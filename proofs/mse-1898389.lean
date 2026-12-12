import OMAStatements.S_mse_1898389
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1898389.main := by
  intro n
  have g1 : ∀ A B C D : ℤ, A - B - C + D = (A - B) - (C - D) := by intros; ring
  have g2 : ∀ A B C D : ℤ, A - B - C + D = (A - C) - (B - D) := by intros; ring
  have d1 : (7 : ℤ) ∣ 2903 - 803 := ⟨300, by norm_num⟩
  have d2 : (7 : ℤ) ∣ 464 - 261 := ⟨29, by norm_num⟩
  have d3 : (271 : ℤ) ∣ 2903 - 464 := ⟨9, by norm_num⟩
  have d4 : (271 : ℤ) ∣ 803 - 261 := ⟨2, by norm_num⟩
  have h7 : (7 : ℤ) ∣ 2903 ^ n - 803 ^ n - 464 ^ n + 261 ^ n := by
    rw [g1]
    exact dvd_sub (dvd_trans d1 (sub_dvd_pow_sub_pow _ _ n)) (dvd_trans d2 (sub_dvd_pow_sub_pow _ _ n))
  have h271 : (271 : ℤ) ∣ 2903 ^ n - 803 ^ n - 464 ^ n + 261 ^ n := by
    rw [g2]
    exact dvd_sub (dvd_trans d3 (sub_dvd_pow_sub_pow _ _ n)) (dvd_trans d4 (sub_dvd_pow_sub_pow _ _ n))
  rw [show (1897 : ℤ) = 7 * 271 by norm_num]
  exact IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)) h7 h271
