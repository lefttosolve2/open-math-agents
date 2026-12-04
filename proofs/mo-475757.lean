import OMAStatements.S_mo_475757

open CategoryTheory MonoidalCategory OMA.S_mo_475757 in
theorem OMA.solution : type_of% @OMA.S_mo_475757.main := by
  intro C _ _ _ D _ _ _ F _ X Y
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left, homComparison,
    MonoidalClosed.uncurry_curry]
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp, ← MonoidalClosed.uncurry_eq,
    dualToHom, MonoidalClosed.uncurry_curry, F.map_comp, F.map_comp,
    Functor.LaxMonoidal.associativity_inv_assoc, ← Functor.LaxMonoidal.μ_natural_left_assoc]
  rw [MonoidalClosed.uncurry_natural_left, dualToHom, MonoidalClosed.uncurry_curry,
    dualComparison, homComparison]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
  have hu : Functor.LaxMonoidal.μ F (𝟙_ C) Y ≫ F.map (λ_ Y).hom =
      Functor.OplaxMonoidal.η F ▷ F.obj Y ≫ (λ_ (F.obj Y)).hom := by
    rw [Functor.LaxMonoidal.left_unitality F Y, ← comp_whiskerRight_assoc,
      Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp]
  simp only [comp_whiskerRight, Category.assoc, Functor.id_obj]
  rw [hu]
