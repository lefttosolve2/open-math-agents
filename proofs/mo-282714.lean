import OMAStatements.S_mo_282714
import Mathlib.CategoryTheory.Adjunction.Limits

namespace OMA.P_mo_282714

open CategoryTheory CategoryTheory.Limits

universe u v

lemma main_proof : type_of% @OMA.S_mo_282714.main := by
  intro C _ T ε δ hε1 hε2 hfrob
  let adj : T.toFunctor ⊣ T.toFunctor :=
    Adjunction.mkOfUnitCounit
      { unit := T.η ≫ δ
        counit := T.μ ≫ ε
        left_triangle := by
          ext X
          simp only [NatTrans.comp_app, Functor.comp_obj, Functor.id_obj,
            Functor.associator_hom_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
            Category.id_comp, Functor.map_comp, Category.assoc]
          have hnat : T.map (T.η.app X) ≫ δ.app (T.obj X) = δ.app X ≫ T.map (T.map (T.η.app X)) :=
            δ.naturality (T.η.app X)
          calc
            T.map (T.η.app X) ≫ T.map (δ.app X) ≫ T.μ.app (T.obj X) ≫ ε.app (T.obj X)
                = T.map (T.η.app X) ≫ (T.map (δ.app X) ≫ T.μ.app (T.obj X)) ≫ ε.app (T.obj X) := by
                    simp [Category.assoc]
            _ = T.map (T.η.app X) ≫ (δ.app (T.obj X) ≫ T.map (T.μ.app X)) ≫ ε.app (T.obj X) := by
                    rw [hfrob X]
            _ = (T.map (T.η.app X) ≫ δ.app (T.obj X)) ≫ T.map (T.μ.app X) ≫ ε.app (T.obj X) := by
                    simp [Category.assoc]
            _ = (δ.app X ≫ T.map (T.map (T.η.app X))) ≫ T.map (T.μ.app X) ≫ ε.app (T.obj X) := by
                    rw [hnat]
            _ = δ.app X ≫ (T.map (T.map (T.η.app X)) ≫ T.map (T.μ.app X)) ≫ ε.app (T.obj X) := by
                    simp [Category.assoc]
            _ = δ.app X ≫ T.map (T.map (T.η.app X) ≫ T.μ.app X) ≫ ε.app (T.obj X) := by
                    rw [← T.toFunctor.map_comp]
            _ = δ.app X ≫ T.map (𝟙 (T.obj X)) ≫ ε.app (T.obj X) := by
                    rw [T.right_unit X]; rfl
            _ = 𝟙 (T.obj X) := by
                    simp [hε1 X]
        right_triangle := by
          ext X
          simp only [NatTrans.comp_app, Functor.comp_obj, Functor.id_obj,
            Functor.associator_inv_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
            Category.id_comp, Functor.map_comp, Category.assoc]
          have hnat : T.η.app (T.obj X) ≫ T.map (δ.app X) = δ.app X ≫ T.η.app (T.obj (T.obj X)) :=
            (T.η.naturality (δ.app X)).symm
          calc
            T.η.app (T.obj X) ≫ δ.app (T.obj X) ≫ T.map (T.μ.app X) ≫ T.map (ε.app X)
                = T.η.app (T.obj X) ≫ (δ.app (T.obj X) ≫ T.map (T.μ.app X)) ≫ T.map (ε.app X) := by
                    simp [Category.assoc]
            _ = T.η.app (T.obj X) ≫ (T.map (δ.app X) ≫ T.μ.app (T.obj X)) ≫ T.map (ε.app X) := by
                    rw [← hfrob X]
            _ = (T.η.app (T.obj X) ≫ T.map (δ.app X)) ≫ T.μ.app (T.obj X) ≫ T.map (ε.app X) := by
                    simp [Category.assoc]
            _ = (δ.app X ≫ T.η.app (T.obj (T.obj X))) ≫ T.μ.app (T.obj X) ≫ T.map (ε.app X) := by
                    rw [hnat]
            _ = δ.app X ≫ (T.η.app (T.obj (T.obj X)) ≫ T.μ.app (T.obj X)) ≫ T.map (ε.app X) := by
                    simp [Category.assoc]
            _ = δ.app X ≫ 𝟙 (T.obj (T.obj X)) ≫ T.map (ε.app X) := by
                    rw [T.left_unit (T.obj X)]; rfl
            _ = 𝟙 (T.obj X) := by
                    simp [hε2 X] }
  have : T.toFunctor.IsRightAdjoint := adj.isRightAdjoint
  exact ⟨inferInstance, inferInstance⟩

end OMA.P_mo_282714

theorem OMA.solution : type_of% @OMA.S_mo_282714.main :=
  OMA.P_mo_282714.main_proof
