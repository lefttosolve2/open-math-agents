import OMAStatements.S_mse_1188819
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1188819.main := by
  intro a b h
  have h' : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
  push_cast at h'
  have key : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨h1, h2⟩ := key _ _ h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h1, (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp h2⟩
