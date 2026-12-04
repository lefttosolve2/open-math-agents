import OMAStatements.S_mse_232035
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_232035.main := by
  rintro ⟨i, j, h⟩
  have key : ∀ a b : ZMod 9, 3 * a ^ 2 + 3 * a + 7 ≠ b ^ 3 := by decide
  have h' : ((3 * i ^ 2 + 3 * i + 7 : ℕ) : ZMod 9) = ((j ^ 3 : ℕ) : ZMod 9) := by rw [h]
  push_cast at h'
  exact key _ _ h'
