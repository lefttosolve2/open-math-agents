import OMAStatements.S_mse_2158204
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2158204.main := by
  intro n
  have h8 : (8 : ℤ) ∣ (n ^ 3 - 1) * n ^ 3 * (n ^ 3 + 1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    push_cast
    have key : ∀ a : ZMod 8, (a ^ 3 - 1) * a ^ 3 * (a ^ 3 + 1) = 0 := by decide
    exact key _
  have h9 : (9 : ℤ) ∣ (n ^ 3 - 1) * n ^ 3 * (n ^ 3 + 1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
    push_cast
    have key : ∀ a : ZMod 9, (a ^ 3 - 1) * a ^ 3 * (a ^ 3 + 1) = 0 := by decide
    exact key _
  have h7 : (7 : ℤ) ∣ (n ^ 3 - 1) * n ^ 3 * (n ^ 3 + 1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    push_cast
    have key : ∀ a : ZMod 7, (a ^ 3 - 1) * a ^ 3 * (a ^ 3 + 1) = 0 := by decide
    exact key _
  rw [show (504 : ℤ) = 8 * 9 * 7 by norm_num]
  have c1 : IsCoprime (8 : ℤ) 9 := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
  have c2 : IsCoprime ((8 : ℤ) * 9) 7 := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
  exact c2.mul_dvd (c1.mul_dvd h8 h9) h7
