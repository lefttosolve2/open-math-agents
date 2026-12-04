import OMAStatements.S_mse_365496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_365496.main := by
  intro x y
  have key : ∀ a b : ZMod 7, a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by decide
  have e : ∀ z : ℤ, (7 : ℤ) ∣ z ↔ ((z : ZMod 7) = 0) := fun z => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  rw [e, e x, e y]
  push_cast
  exact key _ _
