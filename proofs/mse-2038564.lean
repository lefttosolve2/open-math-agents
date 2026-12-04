import OMAStatements.S_mse_2038564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2038564.main := by
  intro x y z h
  have h' := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h'
  have key : ∀ a b c : ZMod 3, a ^ 2 + b ^ 2 = c ^ 2 → a = 0 ∨ b = 0 := by decide
  rcases key _ _ _ h' with h1 | h1
  · left
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp h1
  · right
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mp h1
