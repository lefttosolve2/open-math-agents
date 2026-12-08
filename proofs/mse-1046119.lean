import OMAStatements.S_mse_1046119
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1046119.main := by
  intro a b c h hg h3
  have key : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  have hc : (c : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mpr (by exact_mod_cast h3)
  have hz := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at hz
  rw [hc] at hz
  obtain ⟨ha, hb⟩ := key _ _ (by rw [hz]; ring)
  have da := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha
  have db := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hb
  have hd := Int.dvd_coe_gcd da db
  rw [hg] at hd
  norm_num at hd
