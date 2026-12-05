import OMAStatements.S_mo_243647

open CategoryTheory CategoryTheory.Limits OMA.S_mo_243647

theorem OMA.solution : type_of% @OMA.S_mo_243647.main := by
  refine ⟨fun {C} _ {R B} l r _ => ⟨fun h => ?_, fun ⟨z, hz1, hz2⟩ => ?_⟩, fun {R B} l r => ?_⟩
  · exact h _ (pullback.fst r l) (pullback.snd r l) pullback.condition
  · intro T x y hxy
    refine ⟨pullback.lift x y hxy ≫ z, ?_, ?_⟩
    · rw [Category.assoc, hz1, ← Category.assoc, pullback.lift_fst]
    · rw [Category.assoc, hz2, ← Category.assoc, pullback.lift_snd]
  · rw [epi_iff_surjective]
    constructor
    · intro h a b
      obtain ⟨s, hs⟩ := h (a, b)
      rcases s with x | x
      · left
        simp at hs
        exact ⟨x, hs.1, hs.2⟩
      · right
        simp at hs
        exact ⟨x, hs.2, hs.1⟩
    · intro h ⟨a, b⟩
      rcases h a b with ⟨x, hx1, hx2⟩ | ⟨x, hx1, hx2⟩
      · exact ⟨Sum.inl x, by simp [hx1, hx2]⟩
      · exact ⟨Sum.inr x, by simp [hx1, hx2]⟩
