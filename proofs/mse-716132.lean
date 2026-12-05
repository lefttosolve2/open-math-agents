import OMAStatements.S_mse_716132
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_716132.main := by
  intro a b n hn
  have key : ∀ x : ZMod 2, x ^ n = x := by
    intro x
    rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl
    · exact zero_pow (by omega)
    · exact one_pow n
  apply Int.modEq_iff_dvd.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  push_cast
  simp only [key, sub_self]
