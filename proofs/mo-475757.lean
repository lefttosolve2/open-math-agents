import OMAStatements.S_mo_475757
open OMA.S_mo_475757
open CategoryTheory MonoidalCategory MonoidalClosed

theorem OMA.solution : type_of% @OMA.S_mo_475757.main := by
  intro C _ _ _ D _ _ _ F _ X Y
  apply MonoidalClosed.uncurry_injective
  simp only [uncurry_natural_left, dualToHom, homComparison, uncurry_curry]
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp]
  rw [← uncurry_eq, uncurry_curry]
  rw [F.map_comp, Functor.LaxMonoidal.associativity_inv_assoc]
  rw [associator_inv_naturality_middle_assoc]
  rw [F.map_comp, ← Functor.LaxMonoidal.μ_natural_left_assoc]
  simp only [← comp_whiskerRight_assoc]
  rw [← uncurry_eq, dualComparison, uncurry_natural_right, homComparison, uncurry_curry]
  simp only [comp_whiskerRight, Category.assoc]
  have hunit : Functor.OplaxMonoidal.η F ▷ F.obj Y ≫ (λ_ (F.obj Y)).hom =
      Functor.LaxMonoidal.μ F (𝟙_ C) Y ≫ F.map (λ_ Y).hom := by
    rw [Functor.LaxMonoidal.left_unitality F Y, ← comp_whiskerRight_assoc,
      Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp]
  rw [hunit]
  rfl
