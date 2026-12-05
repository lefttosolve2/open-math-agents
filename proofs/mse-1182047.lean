import OMAStatements.S_mse_1182047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1182047.main := by
  intro x h
  have key : ∀ a : ZMod 49, a ^ 2 + 4 * a + 18 ≠ 0 := by decide
  have e : ∀ z : ℤ, (49 : ℤ) ∣ z ↔ ((z : ZMod 49) = 0) := fun z => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  rw [e] at h
  push_cast at h
  exact key _ h
