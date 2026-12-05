import OMAStatements.S_mse_2525991
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2525991.main := by
  intro a
  have key : ∀ x : ZMod 30, x ^ 25 - x = 0 := by decide
  have e : ∀ z : ℤ, (30 : ℤ) ∣ z ↔ ((z : ZMod 30) = 0) := fun z => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  rw [e]
  push_cast
  exact key _
