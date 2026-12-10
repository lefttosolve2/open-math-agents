import OMAStatements.S_mo_418389
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.W231.aux418389.{u} (C : Type u) [SmallCategory C] (T : Monad (Cᵒᵖ ⥤ Type u))
    (h1 : ∀ (J : Type u) [SmallCategory J] [IsConnected J], PreservesLimitsOfShape J T.toFunctor)
    (h2 : ∀ ⦃X Y : Cᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y), IsPullback f (T.η.app X) (T.η.app Y) (T.map f))
    (_h3 : ∀ ⦃X Y : Cᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      IsPullback (T.map (T.map f)) (T.μ.app X) (T.μ.app Y) (T.map f)) :
    (Comonad.comparison T.adj).IsEquivalence := by
  have hpp : PreservesLimitsOfShape WalkingParallelPair T.toFunctor := by
    have := h1 (ULiftHom.{u} (ULift.{u} WalkingParallelPair))
    exact preservesLimitsOfShape_of_equiv
      (ULiftHomULiftCategory.equiv.{u, u} WalkingParallelPair).symm T.toFunctor
  have hpf : PreservesLimitsOfShape WalkingParallelPair (T.free ⋙ T.forget) := hpp
  have hfree : PreservesLimitsOfShape WalkingParallelPair T.free :=
    ⟨fun {K} => preservesLimit_of_reflects_of_preserves T.free T.forget⟩
  have hri : T.free.ReflectsIsomorphisms := by
    constructor
    intro X Y f hf
    have hTf : IsIso (T.map f) := by
      have : IsIso (T.forget.map (T.free.map f)) := inferInstance
      exact this
    exact (h2 f).isIso_fst_of_isIso
  have hpc : Comonad.PreservesLimitOfIsCoreflexivePair T.free := ⟨fun _ _ _ => inferInstance⟩
  exact (Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms T.adj).eqv

theorem OMA.solution : type_of% @OMA.S_mo_418389.main := OMA.W231.aux418389
