import OMAStatements.S_mse_1729015
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1729015.main := by
  intro a
  have h8 : (8 : ℤ) ∣ a ^ 15 - a ^ 3 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    push_cast
    have key : ∀ b : ZMod 8, b ^ 15 - b ^ 3 = 0 := by decide
    exact key _
  have h9 : (9 : ℤ) ∣ a ^ 15 - a ^ 3 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
    push_cast
    have key : ∀ b : ZMod 9, b ^ 15 - b ^ 3 = 0 := by decide
    exact key _
  have h5 : (5 : ℤ) ∣ a ^ 15 - a ^ 3 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    push_cast
    have key : ∀ b : ZMod 5, b ^ 15 - b ^ 3 = 0 := by decide
    exact key _
  have h7 : (7 : ℤ) ∣ a ^ 15 - a ^ 3 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    push_cast
    have key : ∀ b : ZMod 7, b ^ 15 - b ^ 3 = 0 := by decide
    exact key _
  have h13 : (13 : ℤ) ∣ a ^ 15 - a ^ 3 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp
    push_cast
    have key : ∀ b : ZMod 13, b ^ 15 - b ^ 3 = 0 := by decide
    exact key _
  rw [show ((2 : ℤ) ^ 15 - 2 ^ 3) = 8 * 9 * 5 * 7 * 13 by norm_num]
  have c1 : IsCoprime (8 : ℤ) 9 := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
  have c2 : IsCoprime ((8 : ℤ) * 9) 5 := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
  have c3 : IsCoprime ((8 : ℤ) * 9 * 5) 7 := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
  have c4 : IsCoprime ((8 : ℤ) * 9 * 5 * 7) 13 := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
  exact c4.mul_dvd (c3.mul_dvd (c2.mul_dvd (c1.mul_dvd h8 h9) h5) h7) h13
