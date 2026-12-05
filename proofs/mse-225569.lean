import OMAStatements.S_mse_225569
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_225569.main := by
  intro n
  have h16 : (16 : ℤ) ∣ 121 ^ n - 25 ^ n + 1900 ^ n - (-4) ^ n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp
    push_cast
    rw [show (121 : ZMod 16) = 9 from rfl, show (25 : ZMod 16) = 9 from rfl,
      show (1900 : ZMod 16) = 12 from rfl, show (-4 : ZMod 16) = 12 from rfl]
    ring
  have h125 : (125 : ℤ) ∣ 121 ^ n - 25 ^ n + 1900 ^ n - (-4) ^ n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 125).mp
    push_cast
    rw [show (1900 : ZMod 125) = 25 from rfl, show (-4 : ZMod 125) = 121 from rfl]
    ring
  rw [show (2000 : ℤ) = 16 * 125 by norm_num]
  exact (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num) : IsCoprime (16 : ℤ) 125).mul_dvd h16 h125
