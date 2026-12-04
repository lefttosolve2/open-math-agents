import OMAStatements.S_mo_418389
import Mathlib
open CategoryTheory CategoryTheory.Limits
universe u
private lemma reflFree {D : Type*} [Category* D] (T : Monad D)
    (h : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), IsPullback f (T.η.app X) (T.η.app Y) (T.map f)) :
    T.free.ReflectsIsomorphisms := by
  constructor
  intro X Y f hf
  haveI : IsIso (T.map f) := (Monad.forget T).map_isIso (T.free.map f)
  exact (h f).isIso_fst_of_isIso

theorem OMA.solution : type_of% @OMA.S_mo_418389.main := by
  intro C _ T hc hu hm
  letI := reflFree T hu
  let J := ULiftHom (ULift WalkingParallelPair)
  let e : WalkingParallelPair ≌ J := ULiftHomULiftCategory.equiv WalkingParallelPair
  letI : IsConnected J := isConnected_of_equivalent e
  letI : PreservesLimitsOfShape J T.toFunctor := hc J
  letI : PreservesLimitsOfShape WalkingParallelPair T.toFunctor :=
    preservesLimitsOfShape_of_equiv e.symm T.toFunctor
  have : PreservesLimitsOfShape WalkingParallelPair (T.free ⋙ T.forget) := (inferInstance : PreservesLimitsOfShape WalkingParallelPair T.toFunctor)
  letI : PreservesLimitsOfShape WalkingParallelPair T.free :=
    preservesLimitsOfShape_of_reflects_of_preserves T.free (Monad.forget T)
  have : Comonad.HasEqualizerOfIsCosplitPair T.free := ⟨fun _ _ => inferInstance⟩
  have : Comonad.PreservesLimitOfIsCosplitPair T.free := ⟨fun _ _ => inferInstance⟩
  exact (Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms T.adj).eqv
