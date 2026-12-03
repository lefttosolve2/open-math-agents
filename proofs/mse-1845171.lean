import OMAStatements.S_mse_1845171
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1845171.main := by
  intro n hn
  have key : ∀ b : ZMod 7, b ≠ 0 → b ^ 3 = 1 ∨ b ^ 3 = -1 := by decide
  have hne : (n : ZMod 7) ≠ 0 := by
    intro h0
    exact hn (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd n 7).1 h0)
  rcases key (n : ZMod 7) hne with h | h
  · left
    have : ((n ^ 3 - 1 : ℤ) : ZMod 7) = 0 := by
      push_cast
      simp [h]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 this
  · right
    have : ((n ^ 3 + 1 : ℤ) : ZMod 7) = 0 := by
      push_cast
      simp [h]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 this
