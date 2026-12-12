import OMAStatements.S_mo_282765

open CategoryTheory OMA.S_mo_282765

namespace OMA.P_mo_282765

universe u

def indiscrete (X : Type u) : Cat.{u,u} :=
  letI : Category.{u} X :=
    { Hom := fun _ _ => PUnit
      id := fun _ => PUnit.unit
      comp := fun _ _ => PUnit.unit
      id_comp := fun _ => Subsingleton.elim _ _
      comp_id := fun _ => Subsingleton.elim _ _
      assoc := fun _ _ _ => Subsingleton.elim _ _ }
  Cat.of X

theorem operations : Operations.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    exact ⟨ULift.{u+1} X, ⟨Equiv.ulift.symm⟩⟩
  · intro P
    refine ⟨{ X : Type u // P X }, Subtype.val, Subtype.val_injective, ?_⟩
    intro X
    constructor
    · rintro ⟨⟨Y, hY⟩, rfl⟩
      exact hY
    · intro hX
      exact ⟨⟨X, hX⟩, rfl⟩
  · intro X P F r
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  · intro X Y f hf
    exact ⟨Function.surjInv hf, Function.injective_surjInv hf,
      funext (Function.rightInverse_surjInv hf)⟩

theorem allCategories : AllCategories.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨inferInstance, ?_⟩, ⟨inferInstance, ?_⟩⟩
  · intro X inst
    exact ⟨Cat.of X, rfl⟩
  · intro C D
    exact (Cat.Hom.equivFunctor C D).bijective
  · intro C
    rfl
  · intro C D E f g
    rfl
  · exact ⟨Cat.of (AsSmall.{u+1} Cat.{u,u}), ⟨AsSmall.equiv⟩⟩
  · intro h
    have hinj : Function.Injective (indiscrete.{u}) :=
      Function.LeftInverse.injective (g := fun C : Cat.{u,u} => (C : Type u)) (fun _ => rfl)
    exact not_small_type.{u,u} (small_of_injective hinj)
  · intro h
    have hinj : Function.Injective (fun X : Type u =>
        (⟨indiscrete X, indiscrete X, 𝟙 (indiscrete X)⟩ : Arrows.{u})) :=
      Function.LeftInverse.injective (g := fun a : Arrows.{u} => (a.1 : Type u)) (fun _ => rfl)
    exact not_small_type.{u,u} (small_of_injective hinj)

end OMA.P_mo_282765

theorem OMA.solution : type_of% @OMA.S_mo_282765.main :=
  ⟨OMA.P_mo_282765.operations, OMA.P_mo_282765.allCategories⟩
