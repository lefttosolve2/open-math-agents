import OMAStatements.S_mse_717864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_717864.main := by
  intro α A B
  have e1 : A ⊆ B ↔ A ∩ Bᶜ = ∅ := by
    rw [Set.subset_def, Set.eq_empty_iff_forall_notMem]
    constructor
    · rintro h x ⟨hx, hb⟩
      exact hb (h x hx)
    · intro h x hx
      by_contra hb
      exact h x ⟨hx, hb⟩
  have e2 : A ⊆ B ↔ Aᶜ ∪ B = Set.univ := by
    rw [Set.subset_def, Set.eq_univ_iff_forall]
    constructor
    · intro h x
      by_cases hx : x ∈ A
      · exact Or.inr (h x hx)
      · exact Or.inl hx
    · intro h x hx
      rcases h x with h1 | h1
      · exact absurd hx h1
      · exact h1
  exact ⟨e1, e2⟩
