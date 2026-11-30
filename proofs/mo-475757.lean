import OMAStatements.S_mo_475757
import Mathlib

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_475757.main := by
  intro C _ _ _ D _ _ _ F _ X Y
  apply MonoidalClosed.uncurry_injective
  have h1 :
      MonoidalClosed.uncurry
          (Functor.LaxMonoidal.μ F (X ⟶[C] 𝟙_ C) Y ≫
            F.map (OMA.S_mo_475757.dualToHom X Y) ≫
            OMA.S_mo_475757.homComparison F X Y) =
        (α_ (F.obj X) (F.obj (X ⟶[C] 𝟙_ C)) (F.obj Y)).inv ≫
          (Functor.LaxMonoidal.μ F X (X ⟶[C] 𝟙_ C) ≫ F.map ((ihom.ev X).app (𝟙_ C))) ▷ F.obj Y ≫
          Functor.LaxMonoidal.μ F (𝟙_ C) Y ≫ F.map (λ_ Y).hom := by
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
    simp only [OMA.S_mo_475757.homComparison, MonoidalClosed.uncurry_curry]
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp]
    have hev :
        X ◁ OMA.S_mo_475757.dualToHom X Y ≫ (ihom.ev X).app Y =
          (α_ X (X ⟶[C] 𝟙_ C) Y).inv ≫ (ihom.ev X).app (𝟙_ C) ▷ Y ≫ (λ_ Y).hom := by
      simp [OMA.S_mo_475757.dualToHom]
    rw [hev, F.map_comp, F.map_comp, Functor.LaxMonoidal.associativity_inv_assoc]
    simp only [Category.assoc, comp_whiskerRight, ← Functor.LaxMonoidal.μ_natural_left_assoc,
      Functor.id_obj]
  have h2 :
      MonoidalClosed.uncurry
          (OMA.S_mo_475757.dualComparison F X ▷ F.obj Y ≫
            OMA.S_mo_475757.dualToHom (F.obj X) (F.obj Y)) =
        (α_ (F.obj X) (F.obj (X ⟶[C] 𝟙_ C)) (F.obj Y)).inv ≫
          (Functor.LaxMonoidal.μ F X (X ⟶[C] 𝟙_ C) ≫ F.map ((ihom.ev X).app (𝟙_ C))) ▷ F.obj Y ≫
          Functor.LaxMonoidal.μ F (𝟙_ C) Y ≫ F.map (λ_ Y).hom := by
    rw [MonoidalClosed.uncurry_natural_left]
    simp only [OMA.S_mo_475757.dualToHom, MonoidalClosed.uncurry_curry]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
    have hdual :
        F.obj X ◁ OMA.S_mo_475757.dualComparison F X ≫ (ihom.ev (F.obj X)).app (𝟙_ D) =
          Functor.LaxMonoidal.μ F X (X ⟶[C] 𝟙_ C) ≫
            F.map ((ihom.ev X).app (𝟙_ C)) ≫ Functor.OplaxMonoidal.η F := by
      change MonoidalClosed.uncurry (OMA.S_mo_475757.dualComparison F X) = _
      rw [OMA.S_mo_475757.dualComparison, MonoidalClosed.uncurry_natural_right,
        OMA.S_mo_475757.homComparison, MonoidalClosed.uncurry_curry, Category.assoc]
    rw [hdual, Functor.LaxMonoidal.left_unitality F Y, comp_whiskerRight_assoc,
      comp_whiskerRight_assoc, ← comp_whiskerRight_assoc (Functor.OplaxMonoidal.η F),
      Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp, comp_whiskerRight_assoc]
  rw [h1, h2]
