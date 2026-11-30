import OMAStatements.S_mo_243647

open CategoryTheory CategoryTheory.Limits OMA.S_mo_243647

theorem OMA.solution : type_of% @OMA.S_mo_243647.main := by
  constructor
  · intro C _ R B l r _
    constructor
    · intro h
      exact h _ (pullback.fst r l) (pullback.snd r l) pullback.condition
    · rintro ⟨z, hz₁, hz₂⟩ T x y h
      refine ⟨pullback.lift x y h ≫ z, ?_, ?_⟩
      · rw [Category.assoc, hz₁, ← Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, hz₂, ← Category.assoc, pullback.lift_snd]
  · intro R B l r
    rw [ofHom_epi_iff_surjective]
    constructor
    · intro h a b
      obtain ⟨x | x, hx⟩ := h (a, b)
      · exact Or.inl ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩
      · exact Or.inr ⟨x, congrArg Prod.snd hx, congrArg Prod.fst hx⟩
    · rintro h ⟨a, b⟩
      rcases h a b with ⟨x, hx₁, hx₂⟩ | ⟨x, hx₁, hx₂⟩
      · exact ⟨Sum.inl x, Prod.ext hx₁ hx₂⟩
      · exact ⟨Sum.inr x, Prod.ext hx₂ hx₁⟩
