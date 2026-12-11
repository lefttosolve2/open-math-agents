import OMAStatements.S_mse_1566171
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1566171.main := by
  intro n x y z hn h
  have key : ∀ a : ZMod 9, a ^ 3 = 0 ∨ a ^ 3 = 1 ∨ a ^ 3 = 8 := by decide
  have cube : ∀ t : ℤ, t ^ 3 % 9 = 0 ∨ t ^ 3 % 9 = 1 ∨ t ^ 3 % 9 = 8 := by
    intro t
    rcases key (t : ZMod 9) with h1 | h1 | h1
    · left
      have h2 : ((t ^ 3 : ℤ) : ZMod 9) = ((0 : ℤ) : ZMod 9) := by push_cast; exact h1
      rw [ZMod.intCast_eq_intCast_iff'] at h2
      omega
    · right; left
      have h2 : ((t ^ 3 : ℤ) : ZMod 9) = ((1 : ℤ) : ZMod 9) := by push_cast; exact h1
      rw [ZMod.intCast_eq_intCast_iff'] at h2
      omega
    · right; right
      have h2 : ((t ^ 3 : ℤ) : ZMod 9) = ((8 : ℤ) : ZMod 9) := by push_cast; exact h1
      rw [ZMod.intCast_eq_intCast_iff'] at h2
      omega
  have hx := cube x
  have hy := cube y
  have hz := cube z
  subst h
  omega
