import OMAStatements.S_mse_310449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_310449.main := by
  intro G _ a b hab
  by_contra hc
  push_neg at hc
  obtain ⟨h2, h3⟩ := hc
  apply hab
  calc a = a ^ 3 * (a ^ 2)⁻¹ := by group
    _ = b ^ 3 * (b ^ 2)⁻¹ := by rw [h2, h3]
    _ = b := by group
