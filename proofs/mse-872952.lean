import OMAStatements.S_mse_872952
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_872952.main := by
  intro G _
  constructor
  · intro h a b
    rw [mul_inv_rev]
    exact h _ _
  · intro h a b
    have h1 := h a⁻¹ b⁻¹
    simp only [mul_inv_rev, inv_inv] at h1
    exact h1.symm
