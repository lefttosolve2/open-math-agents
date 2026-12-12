import OMAStatements.S_mo_282765
import Mathlib

-- Problem: mo-282765
-- Upstream: https://mathoverflow.net/questions/282765
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory


namespace OMA.Aux_mo_282765

universe u

theorem operations : OMA.S_mo_282765.Operations.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    exact ⟨ULift.{u+1} X, ⟨Equiv.ulift.symm⟩⟩
  · intro P
    refine ⟨Subtype P, Subtype.val, Subtype.val_injective, ?_⟩
    intro X
    constructor
    · rintro ⟨⟨Y, hY⟩, rfl⟩
      exact hY
    · intro hX
      exact ⟨⟨X, hX⟩, rfl⟩
  · intro X P F r
    exact ⟨small_self _, small_self _, small_self _, small_self _, small_self _⟩
  · intro X Y f hf
    exact ⟨Function.surjInv hf, Function.injective_surjInv hf,
      funext (Function.rightInverse_surjInv hf)⟩

theorem catNotSmall : ¬ Small.{u} Cat.{u,u} := by
  intro h
  have forgetSurjective : Function.Surjective (fun C : Cat.{u,u} => (C : Type u)) := by
    intro X
    let inst : Category.{u} X := {
      Hom _ _ := PUnit.{u+1}
      id _ := PUnit.unit
      comp _ _ := PUnit.unit
      id_comp _ := rfl
      comp_id _ := rfl
      assoc _ _ _ := rfl }
    exact ⟨@Cat.of X inst, rfl⟩
  exact not_small_type.{u,u} (small_of_surjective forgetSurjective)

theorem arrowsNotSmall : ¬ Small.{u} OMA.S_mo_282765.Arrows.{u} := by
  intro h
  have sourceSurjective :
      Function.Surjective (fun f : OMA.S_mo_282765.Arrows.{u} => f.1) :=
    fun C => ⟨⟨C, C, 𝟙 C⟩, rfl⟩
  exact catNotSmall (small_of_surjective sourceSurjective)

theorem allCategories : OMA.S_mo_282765.AllCategories.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨small_self _, catNotSmall⟩,
    ⟨small_self _, arrowsNotSmall⟩⟩
  · intro X inst
    exact ⟨@Cat.of X inst, rfl⟩
  · intro C D
    exact (Cat.Hom.equivFunctor C D).bijective
  · intro C
    exact Cat.Hom.id_toFunctor
  · intro C D E f g
    exact Cat.Hom.comp_toFunctor f g
  · exact ⟨Cat.of (AsSmall.{u+1} Cat.{u,u}), ⟨AsSmall.equiv⟩⟩

end OMA.Aux_mo_282765

theorem OMA.solution : type_of% @OMA.S_mo_282765.main := by
  exact ⟨OMA.Aux_mo_282765.operations, OMA.Aux_mo_282765.allCategories⟩
