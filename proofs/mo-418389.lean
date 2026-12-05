import OMAStatements.S_mo_418389
import Mathlib

open CategoryTheory CategoryTheory.Limits

universe u

theorem OMA.aux (C : Type u) [SmallCategory C] (T : Monad (Cᵒᵖ ⥤ Type u))
    (h1 : ∀ (J : Type u) [SmallCategory J] [IsConnected J], PreservesLimitsOfShape J T.toFunctor)
    (h2 : ∀ ⦃X Y : Cᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y), IsPullback f (T.η.app X) (T.η.app Y) (T.map f)) :
    (Comonad.comparison T.adj).IsEquivalence := by
  have hconn : IsConnected (ULiftHom.{u} (ULift.{u} WalkingParallelPair)) :=
    isConnected_of_equivalent (ULiftHomULiftCategory.equiv.{u, u} WalkingParallelPair)
  have hT' : PreservesLimitsOfShape (ULiftHom.{u} (ULift.{u} WalkingParallelPair)) T.toFunctor :=
    h1 _
  have hT : PreservesLimitsOfShape WalkingParallelPair T.toFunctor :=
    preservesLimitsOfShape_of_equiv
      (ULiftHomULiftCategory.equiv.{u, u} WalkingParallelPair).symm T.toFunctor
  have hcomp : PreservesLimitsOfShape WalkingParallelPair (T.free ⋙ T.forget) := hT
  have hfree : PreservesLimitsOfShape WalkingParallelPair T.free :=
    preservesLimitsOfShape_of_reflects_of_preserves T.free T.forget
  have i1 : Comonad.HasEqualizerOfIsCosplitPair T.free := ⟨fun f g _ => inferInstance⟩
  have i2 : Comonad.PreservesLimitOfIsCosplitPair T.free := ⟨fun f g _ => inferInstance⟩
  have i3 : T.free.ReflectsIsomorphisms := ⟨fun {X Y} f hf => by
    have hi : IsIso (T.forget.map (T.free.map f)) := inferInstance
    have hi' : IsIso (T.map f) := hi
    exact (h2 f).isIso_fst_of_isIso hi'⟩
  exact (Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms T.adj).eqv

theorem OMA.solution : type_of% @OMA.S_mo_418389.main := by
  intro C _ T h1 h2 _
  exact OMA.aux C T h1 h2
