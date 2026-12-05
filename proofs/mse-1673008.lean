import OMAStatements.S_mse_1673008
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1673008.main := by
  intro n
  have h64 : (64 : ℤ) ∣ n ^ 9 - 6 * n ^ 7 + 9 * n ^ 5 - 4 * n ^ 3 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 64).mp
    push_cast
    have key : ∀ a : ZMod 64, a ^ 9 - 6 * a ^ 7 + 9 * a ^ 5 - 4 * a ^ 3 = 0 := by decide
    exact key _
  have h27 : (27 : ℤ) ∣ n ^ 9 - 6 * n ^ 7 + 9 * n ^ 5 - 4 * n ^ 3 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp
    push_cast
    have key : ∀ a : ZMod 27, a ^ 9 - 6 * a ^ 7 + 9 * a ^ 5 - 4 * a ^ 3 = 0 := by decide
    exact key _
  have h5 : (5 : ℤ) ∣ n ^ 9 - 6 * n ^ 7 + 9 * n ^ 5 - 4 * n ^ 3 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    push_cast
    rw [show (6 : ZMod 5) = 1 from rfl, show (9 : ZMod 5) = 4 from rfl]
    have key : ∀ a : ZMod 5, a ^ 9 - 1 * a ^ 7 + 4 * a ^ 5 - 4 * a ^ 3 = 0 := by decide
    exact key _
  rw [show (8640 : ℤ) = 64 * 27 * 5 by norm_num]
  have c1 : IsCoprime (64 : ℤ) 27 := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
  have c2 : IsCoprime ((64 : ℤ) * 27) 5 := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
  exact c2.mul_dvd (c1.mul_dvd h64 h27) h5
