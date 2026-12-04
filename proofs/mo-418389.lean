import OMAStatements.S_mo_418389
import Mathlib

open OMA.S_mo_418389

open CategoryTheory CategoryTheory.Limits

universe u

namespace OMA.P_mo_418389

/-- The unit being cartesian makes `T` conservative, hence `T.free` reflects isomorphisms;
`T` preserves equalizers (a connected limit), hence `T.free` preserves coreflexive equalizers
because the monadic forgetful functor reflects limits. The crude comonadicity theorem concludes. -/
theorem helper (C : Type u) [SmallCategory C] (T : Monad (Cᵒᵖ ⥤ Type u))
    (hT : ∀ (J : Type u) [SmallCategory J] [IsConnected J], PreservesLimitsOfShape J T.toFunctor)
    (hη : ∀ ⦃X Y : Cᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y), IsPullback f (T.η.app X) (T.η.app Y) (T.map f)) :
    (Comonad.comparison T.adj).IsEquivalence := by
  have hc : IsConnected (ULiftHom.{u} (ULift.{u} WalkingParallelPair)) :=
    isConnected_of_equivalent (ULiftHomULiftCategory.equiv.{u, u} WalkingParallelPair)
  have hEq : PreservesLimitsOfShape WalkingParallelPair T.toFunctor := by
    have := hT (ULiftHom.{u} (ULift.{u} WalkingParallelPair))
    exact preservesLimitsOfShape_of_equiv
      (ULiftHomULiftCategory.equiv.{u, u} WalkingParallelPair).symm _
  have : T.free.ReflectsIsomorphisms := ⟨fun {X Y} f hf => by
    have : IsIso (T.map f) := (inferInstance : IsIso (T.forget.map (T.free.map f)))
    exact (hη f).isIso_fst_of_isIso⟩
  have : Comonad.PreservesLimitOfIsCoreflexivePair T.free := ⟨fun A B f g _ => by
    have : PreservesLimit (parallelPair f g) (T.free ⋙ T.forget) :=
      (inferInstance : PreservesLimit (parallelPair f g) T.toFunctor)
    exact preservesLimit_of_reflects_of_preserves T.free T.forget⟩
  exact (Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms T.adj).eqv

end OMA.P_mo_418389

theorem OMA.solution : type_of% @OMA.S_mo_418389.main := by
  intro C _ T hT hη _
  exact OMA.P_mo_418389.helper C T hT hη
