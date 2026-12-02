import OMAStatements.S_mo_243647

open OMA.S_mo_243647 CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_243647.main := by
  constructor
  · intro C _ R B l r _
    constructor
    · intro h
      exact h (pullback r l) (pullback.fst r l) (pullback.snd r l) pullback.condition
    · rintro ⟨z, hl, hr⟩ T x y hxy
      refine ⟨pullback.lift x y hxy ≫ z, ?_, ?_⟩
      · rw [Category.assoc, hl, ← Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, hr, ← Category.assoc, pullback.lift_snd]
  · intro R B l r
    rw [ofHom_epi_iff_surjective]
    constructor
    · intro h a b
      obtain ⟨x, hx⟩ := h (a,b)
      cases x with
      | inl x => exact Or.inl ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩
      | inr x => exact Or.inr ⟨x, congrArg Prod.snd hx, congrArg Prod.fst hx⟩
    · rintro h ⟨a,b⟩
      rcases h a b with ⟨x, hx, hy⟩ | ⟨x, hx, hy⟩
      · exact ⟨Sum.inl x, Prod.ext hx hy⟩
      · exact ⟨Sum.inr x, Prod.ext hy hx⟩
