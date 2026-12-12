import OMAStatements.S_mse_1185348
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1185348.main := by
  intro α U A _
  refine ⟨U \ A, ⟨fun x hx => hx.1, fun C hC => ?_⟩, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, hxa⟩
      exact ⟨hx, hC hx, hxa⟩
    · rintro ⟨hx, _, hxa⟩
      exact ⟨hx, hxa⟩
  · rintro B ⟨hBU, hB⟩
    rw [hB U subset_rfl]
    ext x
    exact ⟨fun h => ⟨hBU h, h⟩, fun h => h.2⟩
