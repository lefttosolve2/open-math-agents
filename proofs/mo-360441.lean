import OMAStatements.S_mo_360441
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_360441.main := fun p12 p13 p14 p23 p24 p34 => ⟨fun ⟨h1, h2, h3⟩ => by
    rw [h1, h2] at h3
    simp at h3
    rcases h3 with h | h
    · exact Or.inl ⟨h1, h2, h⟩
    · exact Or.inr ⟨h1, h2, h⟩,
  fun h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine ⟨h1, h2, ?_⟩
      rw [h1, h2, h3]
      ring
    · refine ⟨h1, h2, ?_⟩
      rw [h1, h2, h3]
      ring⟩
