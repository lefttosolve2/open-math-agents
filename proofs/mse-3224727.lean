import OMAStatements.S_mse_3224727
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3224727.main := by
  intro G _ x a
  ext g
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · intro h
    refine ⟨x * g * x⁻¹, ?_, by group⟩
    calc x * g * x⁻¹ * a = x * (g * (x⁻¹ * a * x)) * x⁻¹ := by group
      _ = x * (x⁻¹ * a * x * g) * x⁻¹ := by rw [h]
      _ = a * (x * g * x⁻¹) := by group
  · rintro ⟨y, hy, rfl⟩
    calc x⁻¹ * y * x * (x⁻¹ * a * x) = x⁻¹ * (y * a) * x := by group
      _ = x⁻¹ * (a * y) * x := by rw [hy]
      _ = x⁻¹ * a * x * (x⁻¹ * y * x) := by group
