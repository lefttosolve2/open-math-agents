import OMAStatements.S_mse_3037752
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3037752.main := by
  intro G _ H a
  refine ⟨H.map (MulAut.conj a).toMonoidHom, ?_⟩
  ext x
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨a * h * a⁻¹, ⟨h, hh, rfl⟩, by show a * h * a⁻¹ * a = a * h; group⟩
  · rintro ⟨k, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨h, hh, by show a * h = a * h * a⁻¹ * a; group⟩
