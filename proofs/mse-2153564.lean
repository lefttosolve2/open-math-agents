import OMAStatements.S_mse_2153564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2153564.main := by
  intro a b c h
  have key : ∀ x : ZMod 9, 3 * x = 0 ∨ x ^ 3 = 1 ∨ x ^ 3 = 8 := by decide
  have cube : ∀ t : ℤ, (3 : ℤ) ∣ t ∨ t ^ 3 % 9 = 1 ∨ t ^ 3 % 9 = 8 := by
    intro t
    rcases key (t : ZMod 9) with h1 | h1 | h1
    · left
      have h2 : ((3 * t : ℤ) : ZMod 9) = 0 := by push_cast; exact h1
      have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp h2
      omega
    · right; left
      have h2 : ((t ^ 3 : ℤ) : ZMod 9) = ((1 : ℤ) : ZMod 9) := by push_cast; exact h1
      rw [ZMod.intCast_eq_intCast_iff'] at h2
      omega
    · right; right
      have h2 : ((t ^ 3 : ℤ) : ZMod 9) = ((8 : ℤ) : ZMod 9) := by push_cast; exact h1
      rw [ZMod.intCast_eq_intCast_iff'] at h2
      omega
  rcases cube a with ha | ha
  · exact Or.inl ha
  rcases cube b with hb | hb
  · exact Or.inr (Or.inl hb)
  rcases cube c with hc | hc
  · exact Or.inr (Or.inr hc)
  exfalso
  omega
