import OMAStatements.S_mse_1523578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1523578.main := by
  intro a
  have key : ∀ x : ZMod 42, x ^ 7 - x = 0 := by decide
  have e : ∀ z : ℤ, (42 : ℤ) ∣ z ↔ ((z : ZMod 42) = 0) := fun z => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  rw [e]
  push_cast
  exact key _
