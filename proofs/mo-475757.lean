import OMAStatements.S_mo_475757

open CategoryTheory MonoidalCategory OMA.S_mo_475757

theorem OMA.solution : type_of% @OMA.S_mo_475757.main := by
  intro C _ _ _ D _ _ _ F _ X Y
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left]
  simp only [homComparison, dualToHom, MonoidalClosed.uncurry_curry]
  have hrhs_ev : F.obj X ◁ dualComparison F X ≫ (ihom.ev (F.obj X)).app (𝟙_ D) =
      Functor.LaxMonoidal.μ F X (X ⟶[C] 𝟙_ C) ≫ F.map ((ihom.ev X).app (𝟙_ C)) ≫
        Functor.OplaxMonoidal.η F := by
    rw [← MonoidalClosed.uncurry_eq, dualComparison, MonoidalClosed.uncurry_natural_right,
      homComparison, MonoidalClosed.uncurry_curry, Category.assoc]
  have hlhs_ev : X ◁ dualToHom X Y ≫ (ihom.ev X).app Y =
      (α_ X (X ⟶[C] 𝟙_ C) Y).inv ≫ (ihom.ev X).app (𝟙_ C) ▷ Y ≫ (λ_ Y).hom := by
    rw [← MonoidalClosed.uncurry_eq, dualToHom, MonoidalClosed.uncurry_curry]
  have hunit : Functor.LaxMonoidal.μ F (𝟙_ C) Y ≫ F.map (λ_ Y).hom =
      Functor.OplaxMonoidal.η F ▷ F.obj Y ≫ (λ_ (F.obj Y)).hom := by
    calc Functor.LaxMonoidal.μ F (𝟙_ C) Y ≫ F.map (λ_ Y).hom
        = (𝟙 (F.obj (𝟙_ C)) ▷ F.obj Y) ≫ Functor.LaxMonoidal.μ F (𝟙_ C) Y ≫ F.map (λ_ Y).hom := by
          simp
      _ = ((Functor.OplaxMonoidal.η F ≫ Functor.LaxMonoidal.ε F) ▷ F.obj Y) ≫
            Functor.LaxMonoidal.μ F (𝟙_ C) Y ≫ F.map (λ_ Y).hom := by
          rw [Functor.Monoidal.η_ε]
      _ = Functor.OplaxMonoidal.η F ▷ F.obj Y ≫
            (Functor.LaxMonoidal.ε F ▷ F.obj Y ≫ Functor.LaxMonoidal.μ F (𝟙_ C) Y ≫
              F.map (λ_ Y).hom) := by
          rw [comp_whiskerRight, Category.assoc]
      _ = Functor.OplaxMonoidal.η F ▷ F.obj Y ≫ (λ_ (F.obj Y)).hom := by
          rw [← Functor.LaxMonoidal.left_unitality]
  calc F.obj X ◁ Functor.LaxMonoidal.μ F (X ⟶[C] 𝟙_ C) Y ≫
        (F.obj X ◁ F.map (dualToHom X Y) ≫
          (Functor.LaxMonoidal.μ F X (X ⟶[C] Y) ≫ F.map ((ihom.ev X).app Y)))
      = F.obj X ◁ Functor.LaxMonoidal.μ F (X ⟶[C] 𝟙_ C) Y ≫
          Functor.LaxMonoidal.μ F X ((X ⟶[C] 𝟙_ C) ⊗ Y) ≫
            F.map (X ◁ dualToHom X Y ≫ (ihom.ev X).app Y) := by
        rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp]
    _ = (F.obj X ◁ Functor.LaxMonoidal.μ F (X ⟶[C] 𝟙_ C) Y ≫
          Functor.LaxMonoidal.μ F X ((X ⟶[C] 𝟙_ C) ⊗ Y) ≫
            F.map (α_ X (X ⟶[C] 𝟙_ C) Y).inv) ≫
          F.map ((ihom.ev X).app (𝟙_ C) ▷ Y) ≫ F.map (λ_ Y).hom := by
        rw [hlhs_ev, F.map_comp, F.map_comp, Category.assoc, Category.assoc]
    _ = (α_ (F.obj X) (F.obj (X ⟶[C] 𝟙_ C)) (F.obj Y)).inv ≫
          Functor.LaxMonoidal.μ F X (X ⟶[C] 𝟙_ C) ▷ F.obj Y ≫
            (Functor.LaxMonoidal.μ F (X ⊗ (X ⟶[C] 𝟙_ C)) Y ≫
              F.map ((ihom.ev X).app (𝟙_ C) ▷ Y)) ≫ F.map (λ_ Y).hom := by
        rw [Functor.LaxMonoidal.associativity_inv, Category.assoc, Category.assoc, Category.assoc]
    _ = (α_ (F.obj X) (F.obj (X ⟶[C] 𝟙_ C)) (F.obj Y)).inv ≫
          Functor.LaxMonoidal.μ F X (X ⟶[C] 𝟙_ C) ▷ F.obj Y ≫
            F.map ((ihom.ev X).app (𝟙_ C)) ▷ F.obj Y ≫
              (Functor.LaxMonoidal.μ F (𝟙_ C) Y ≫ F.map (λ_ Y).hom) := by
        rw [← Functor.LaxMonoidal.μ_natural_left, Category.assoc]
        rfl
    _ = (α_ (F.obj X) (F.obj (X ⟶[C] 𝟙_ C)) (F.obj Y)).inv ≫
          (Functor.LaxMonoidal.μ F X (X ⟶[C] 𝟙_ C) ≫ F.map ((ihom.ev X).app (𝟙_ C)) ≫
            Functor.OplaxMonoidal.η F) ▷ F.obj Y ≫ (λ_ (F.obj Y)).hom := by
        rw [hunit, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
    _ = (α_ (F.obj X) (F.obj (X ⟶[C] 𝟙_ C)) (F.obj Y)).inv ≫
          (F.obj X ◁ dualComparison F X ≫ (ihom.ev (F.obj X)).app (𝟙_ D)) ▷ F.obj Y ≫
            (λ_ (F.obj Y)).hom := by
        rw [hrhs_ev]
    _ = F.obj X ◁ (dualComparison F X ▷ F.obj Y) ≫
          (α_ (F.obj X) (F.obj X ⟶[D] 𝟙_ D) (F.obj Y)).inv ≫
            (ihom.ev (F.obj X)).app (𝟙_ D) ▷ F.obj Y ≫ (λ_ (F.obj Y)).hom := by
        rw [comp_whiskerRight, Category.assoc, associator_inv_naturality_middle_assoc]
