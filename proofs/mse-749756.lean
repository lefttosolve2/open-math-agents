import OMAStatements.S_mse_749756
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_749756.main := by
  rintro m n ⟨k, h⟩
  have hall : ∀ a b c : ZMod 8, (2 * a + 1) ^ 2 - 4 * (2 * b + 1) ≠ c ^ 2 := by decide +kernel
  have h2 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h2
  exact hall _ _ _ h2
