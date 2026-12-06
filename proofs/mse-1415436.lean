import OMAStatements.S_mse_1415436
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1415436.main := by
  intro E A B
  constructor
  · intro h
    obtain ⟨X, h1, h2⟩ := h A ∅ subset_rfl (Set.empty_subset B)
    ext x
    constructor
    · rintro ⟨hA, hB⟩
      have hX : x ∈ A ∩ X := by rw [h1]; exact hA
      have h3 : x ∈ B ∩ X := ⟨hB, hX.2⟩
      rw [h2] at h3
      exact h3
    · intro hx
      simp at hx
  · intro h U V hU hV
    refine ⟨U ∪ V, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨hA, hx | hx⟩
        · exact hx
        · have h3 : x ∈ A ∩ B := ⟨hA, hV hx⟩
          rw [h] at h3
          simp at h3
      · intro hx
        exact ⟨hU hx, Or.inl hx⟩
    · ext x
      constructor
      · rintro ⟨hB, hx | hx⟩
        · have h3 : x ∈ A ∩ B := ⟨hU hx, hB⟩
          rw [h] at h3
          simp at h3
        · exact hx
      · intro hx
        exact ⟨hV hx, Or.inr hx⟩
