import OMAStatements.S_mo_442137
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442137.main := by
  intro A B f
  refine ⟨⟨GaloisConnection.adjunction (fun s t => ?_)⟩, ⟨GaloisConnection.adjunction (fun s t => ?_)⟩⟩
  · exact Set.image_subset_iff
  · show f ⁻¹' s ⊆ t ↔ s ⊆ {b | ∀ a, f a = b → a ∈ t}
    constructor
    · intro h b hb a ha
      exact h (show f a ∈ s by rw [ha]; exact hb)
    · intro h a ha
      exact h ha a rfl
