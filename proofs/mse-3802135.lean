import OMAStatements.S_mse_3802135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3802135.main := by
  intro a b c h
  have h' : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 3) = ((c ^ 2 : ℤ) : ZMod 3) := by rw [h]
  push_cast at h'
  have key : ∀ x y z : ZMod 3, x ^ 2 + y ^ 2 = z ^ 2 → x = 0 ∨ y = 0 ∨ z = 0 := by decide
  rcases key _ _ _ h' with h1 | h1 | h1
  · left
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h1
  · right
    left
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp h1
  · right
    right
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp h1
