import OMAStatements.S_mse_2278550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2278550.main := by
  intro G _ H g
  ext y
  constructor
  · rintro ⟨k, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨h⁻¹, H.inv_mem hh, by group⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h⁻¹ * g, ⟨h⁻¹, H.inv_mem hh, rfl⟩, by group⟩
