import OMAStatements.S_mse_567845
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_567845.main := by
  intro G _ a
  constructor
  · rintro ⟨x, h⟩
    refine ⟨x * a, ?_⟩
    have h2 : x ^ 2 * a * x * a = 1 := by rw [h, inv_mul_cancel]
    calc a = x⁻¹ * (x ^ 2 * a * x * a) * (x * a) := by rw [h2]; group
      _ = (x * a) ^ 3 := by rw [pow_three]; group
  · rintro ⟨y, rfl⟩
    exact ⟨(y ^ 2)⁻¹, by group⟩
