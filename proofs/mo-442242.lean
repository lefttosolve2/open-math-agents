import OMAStatements.S_mo_442242
open CategoryTheory Limits AlgebraicGeometry
universe u
private instance smoothDescent : MorphismProperty.DescendsAlong (@Smooth : MorphismProperty Scheme.{u}) (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  HasRingHomProperty.descendsAlong_flat RingHom.Smooth.codescendsAlong_faithfullyFlat

theorem OMA.solution : type_of% @OMA.S_mo_442242.main := by
  intro k _ K _ _ _ X Y p q f h
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let m := pullback.map p g q g f (𝟙 _) (𝟙 _) (by simp [h]) (by simp)
  change Smooth m ↔ Smooth f
  have sq : IsPullback m (pullback.fst p g) (pullback.fst q g) f := by
    apply IsPullback.of_right (h₁₂ := pullback.snd q g) (h₂₂ := q) (v₁₃ := g)
    · simp only [m, pullback.map, pullback.lift_snd, Category.comp_id, h]
      exact (IsPullback.of_hasPullback p g).flip
    · exact pullback.lift_fst _ _ _
    · exact (IsPullback.of_hasPullback q g).flip
  have : Surjective g := by dsimp [g]; infer_instance
  have : Flat g := by dsimp [g]; infer_instance
  have : QuasiCompact g := by dsimp [g]; infer_instance
  exact MorphismProperty.iff_of_isPullback (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
