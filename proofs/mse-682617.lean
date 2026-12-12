import OMAStatements.S_mse_682617
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_682617.main := by
  intro α A B C
  ext x
  constructor
  · rintro (⟨hb, ha⟩ | ⟨hc, ha⟩)
    · exact ⟨Or.inl hb, ha⟩
    · exact ⟨Or.inr hc, ha⟩
  · rintro ⟨hbc, ha⟩
    rcases hbc with hb | hc
    · exact Or.inl ⟨hb, ha⟩
    · exact Or.inr ⟨hc, ha⟩
