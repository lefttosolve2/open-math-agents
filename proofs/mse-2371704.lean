import OMAStatements.S_mse_2371704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2371704.main := by
  intro x
  have key : ∀ a : ZMod 17, a ^ 35 + 5 * a ^ 19 + 11 * a ^ 3 = 0 := by decide
  have e : ∀ z : ℤ, (17 : ℤ) ∣ z ↔ ((z : ZMod 17) = 0) := fun z => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  rw [e]
  push_cast
  exact key _
