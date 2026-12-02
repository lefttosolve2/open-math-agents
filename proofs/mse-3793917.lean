import OMAStatements.S_mse_3793917
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3793917.main := by
  intro α A B C
  constructor
  · intro h x hx
    have h2 : x ∈ (A ∩ B) ∪ C := Or.inr hx
    rw [h] at h2
    exact h2.1
  · intro h
    ext x
    constructor
    · rintro (⟨ha, hb⟩ | hc)
      · exact ⟨ha, Or.inl hb⟩
      · exact ⟨h hc, Or.inr hc⟩
    · rintro ⟨ha, hb | hc⟩
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr hc
