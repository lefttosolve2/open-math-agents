import OMAStatements.S_mo_484119
import Mathlib

/-!
Proof. The square `m.algebraFunctor ⋙ forget T = forget S ⋙ F` commutes on the nose. Since `C` is
locally presentable it is cocomplete, and since `S` preserves reflexive coequalizers, `forget S`
creates and hence preserves them; so does `F`, hence the composite does. Since `T` preserves
reflexive coequalizers, `forget T` creates and hence reflects them. Therefore `m.algebraFunctor`
preserves reflexive coequalizers.
-/

namespace OMA.P484119

open CategoryTheory Category Limits OMA.S_mo_484119

universe u₁ u₂ v₁ v₂ w

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

def sq {S : Monad C} {T : Monad D} {F : C ⥤ D} (m : LaxMonadMorphism S T F) :
    S.forget ⋙ F ≅ m.algebraFunctor ⋙ T.forget :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

lemma hasShape [IsLocallyPresentable.{w} C] : HasColimitsOfShape WalkingReflexivePair C := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  have : HasColimitsOfSize.{w, w} C := inferInstance
  have : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink.{0, 0, w, w} C
  infer_instance

end OMA.P484119

open CategoryTheory Limits OMA.P484119 in
theorem OMA.solution : type_of% @OMA.S_mo_484119.main := by
  intro C _ D _ hC _ S T _ _ F m _ _ _
  have := @hasShape _ _ hC
  have : PreservesColimitsOfShape WalkingReflexivePair (S.forget ⋙ F) := inferInstance
  have : PreservesColimitsOfShape WalkingReflexivePair (m.algebraFunctor ⋙ T.forget) :=
    preservesColimitsOfShape_of_natIso (sq m)
  exact preservesColimitsOfShape_of_reflects_of_preserves _ T.forget
