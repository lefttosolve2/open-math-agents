import OMAStatements.S_mse_3966486
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3966486.main := by
  intro G _ a b h4 h
  have h1 : a = b⁻¹ * a ^ 2 * b := by
    rw [mul_assoc, h, inv_mul_cancel_left]
  have h4' : a ^ 2 * a ^ 2 = 1 := by
    rw [← pow_add]
    exact h4
  have h2 : a ^ 2 = 1 := by
    have e : a ^ 2 = b⁻¹ * (a ^ 2 * a ^ 2) * b := by
      calc a ^ 2 = (b⁻¹ * a ^ 2 * b) ^ 2 := by rw [← h1]
        _ = (b⁻¹ * a ^ 2 * b) * (b⁻¹ * a ^ 2 * b) := sq _
        _ = b⁻¹ * (a ^ 2 * a ^ 2) * b := by simp only [mul_assoc, mul_inv_cancel_left]
    rw [e, h4']
    simp
  rw [h1, h2]
  simp
