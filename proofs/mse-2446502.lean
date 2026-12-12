import OMAStatements.S_mse_2446502
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2446502.main := by
  intro a b c _ _ _ h
  have h2 := congrArg (fun z : ℤ => (z : ZMod 2)) h
  have h5 := congrArg (fun z : ℤ => (z : ZMod 5)) h
  push_cast at h2 h5
  constructor
  · rcases (by decide : ∀ x y z : ZMod 2, x ^ 2 = y ^ 2 + z ^ 2 → x = 0 ∨ y = 0 ∨ z = 0) _ _ _ h2 with h | h | h
    · left; exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h
    · right; left; exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp h
    · right; right; exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mp h
  · rcases (by decide : ∀ x y z : ZMod 5, x ^ 2 = y ^ 2 + z ^ 2 → x = 0 ∨ y = 0 ∨ z = 0) _ _ _ h5 with h | h | h
    · left; exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp h
    · right; left; exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp h
    · right; right; exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd c 5).mp h
