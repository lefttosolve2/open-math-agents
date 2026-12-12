import OMAStatements.S_mo_491348

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_491348.main := by
  intro C _ _ X Y f
  constructor
  · intro hf
    letI : Mono f := hf
    have projections : pullback.fst f f = pullback.snd f f :=
      (cancel_mono f).mp pullback.condition
    let diagonal : X ⟶ pullback f f := pullback.lift (𝟙 X) (𝟙 X) rfl
    have section_eq : diagonal ≫ pullback.fst f f = 𝟙 X := by
      simp [diagonal, pullback.lift_fst]
    have retraction_eq : pullback.fst f f ≫ diagonal = 𝟙 (pullback f f) := by
      apply pullback.hom_ext
      · simp [Category.assoc, section_eq]
      · simpa [Category.assoc, diagonal, pullback.lift_snd] using projections
    exact ⟨⟨diagonal, retraction_eq, section_eq⟩⟩
  · intro hf
    letI : IsIso (pullback.fst f f) := hf
    let diagonal : X ⟶ pullback f f := pullback.lift (𝟙 X) (𝟙 X) rfl
    have retraction_eq : pullback.fst f f ≫ diagonal = 𝟙 (pullback f f) := by
      apply (cancel_mono (pullback.fst f f)).mp
      simp [Category.assoc, diagonal, pullback.lift_fst]
    have projections : pullback.fst f f = pullback.snd f f := by
      have h := congrArg (fun k => k ≫ pullback.snd f f) retraction_eq
      simpa [Category.assoc, diagonal, pullback.lift_snd] using h
    constructor
    intro Z g h eq
    calc
      g = pullback.lift g h eq ≫ pullback.fst f f := by rw [pullback.lift_fst]
      _ = pullback.lift g h eq ≫ pullback.snd f f := by rw [projections]
      _ = h := pullback.lift_snd g h eq
