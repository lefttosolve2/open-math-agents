import OMAStatements.S_mse_754360
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_754360.main := by
  intro a ha
  obtain ⟨k, rfl⟩ := ha
  have h8 : (8 : ℤ) ∣ (2 * k + 1) ^ 7 - (2 * k + 1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    push_cast
    have key : ∀ b : ZMod 8, (2 * b + 1) ^ 7 - (2 * b + 1) = 0 := by decide
    exact key _
  have h3 : (3 : ℤ) ∣ (2 * k + 1) ^ 7 - (2 * k + 1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    have key : ∀ b : ZMod 3, (2 * b + 1) ^ 7 - (2 * b + 1) = 0 := by decide
    exact key _
  have h7 : (7 : ℤ) ∣ (2 * k + 1) ^ 7 - (2 * k + 1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    push_cast
    have key : ∀ b : ZMod 7, (2 * b + 1) ^ 7 - (2 * b + 1) = 0 := by decide
    exact key _
  rw [show (168 : ℤ) = 8 * 3 * 7 by norm_num]
  have c1 : IsCoprime (8 : ℤ) 3 := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
  have c2 : IsCoprime ((8 : ℤ) * 3) 7 := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
  exact c2.mul_dvd (c1.mul_dvd h8 h3) h7
