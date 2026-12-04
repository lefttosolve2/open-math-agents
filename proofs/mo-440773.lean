import OMAStatements.S_mo_440773
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_440773.main := by
  intro X _ _ f hf
  let g : ConnectedComponents X → ℝ :=
    Quotient.lift f fun a b hab =>
      hf a b (connectedComponent_eq_iff_mem.mp (Quotient.exact (Quotient.sound hab)))
  have hrange : Set.range f = Set.range g := by
    ext r
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨ConnectedComponents.mk x, rfl⟩
    · rintro ⟨c, rfl⟩; obtain ⟨x, rfl⟩ := Quotient.exists_rep c; exact ⟨x, rfl⟩
  rw [hrange]
  exact Set.finite_range g
