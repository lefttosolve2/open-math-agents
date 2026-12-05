import OMAStatements.S_mse_779784
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_779784.main := by
  rintro ⟨a, b, c, k, h⟩
  have h' := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h'
  rw [show (8 : ZMod 8) = 0 from rfl, zero_mul, zero_add] at h'
  have sq : ∀ x : ZMod 8, x ^ 2 = 0 ∨ x ^ 2 = 1 ∨ x ^ 2 = 4 := by decide
  rcases sq (a : ZMod 8) with ha | ha | ha <;> rcases sq (b : ZMod 8) with hb | hb | hb <;>
    rcases sq (c : ZMod 8) with hc | hc | hc <;> rw [ha, hb, hc] at h' <;> revert h' <;> decide
