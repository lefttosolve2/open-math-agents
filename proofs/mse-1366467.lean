import OMAStatements.S_mse_1366467
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1366467.main := by
  intro x h
  have key : ∀ a : ZMod 4, a ^ 3 - 2 ≠ 0 := by decide
  have e : ∀ z : ℤ, (4 : ℤ) ∣ z ↔ ((z : ZMod 4) = 0) := fun z => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  rw [e] at h
  push_cast at h
  exact key _ h
