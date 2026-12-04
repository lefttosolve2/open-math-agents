import OMAStatements.S_mo_453356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_453356.main := by
  rintro a b (h | h)
  · exact ⟨0, a⁻¹, by rw [mul_inv_cancel₀ h]; ring⟩
  · exact ⟨-b⁻¹, 0, by rw [mul_neg, mul_inv_cancel₀ h]; ring⟩
