import OMAStatements.S_mse_155532
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_155532.main := by
  intro a h
  have key : ∀ x : ZMod 35, x ^ 13 = x := by decide
  have h1 : (35 : ℤ) ∣ a * (a ^ 12 - 1) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a * (a ^ 12 - 1)) 35).mp (by
      push_cast
      rw [mul_sub, ← pow_succ', key]
      ring)
    exact_mod_cast this
  have hc : IsCoprime (35 : ℤ) a := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact h
  exact (Int.modEq_iff_dvd.mpr (hc.dvd_of_dvd_mul_left h1)).symm
