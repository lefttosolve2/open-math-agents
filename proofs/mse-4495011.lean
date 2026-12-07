import OMAStatements.S_mse_4495011
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4495011.main := by
  intro G _ g h H
  rw [Subgroup.mem_center_iff]
  intro x
  have e := H x
  calc x * (h⁻¹ * g) = h⁻¹ * (h * x * h⁻¹) * g := by group
    _ = h⁻¹ * (g * x * g⁻¹) * g := by rw [e]
    _ = h⁻¹ * g * x := by group
