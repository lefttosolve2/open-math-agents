import OMAStatements.S_mo_418389
import Mathlib

namespace OMA.MO418389

open CategoryTheory CategoryTheory.Limits

universe u

variable {C : Type u} [SmallCategory C]

lemma free_reflectsIsomorphisms (T : Monad (Cᵒᵖ ⥤ Type u))
    (hη : ∀ ⦃X Y : Cᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y), IsPullback f (T.η.app X) (T.η.app Y) (T.map f)) :
    T.free.ReflectsIsomorphisms := by
  refine ⟨fun {X Y} f hf => ?_⟩
  have h1 : IsIso (T.forget.map (T.free.map f)) := inferInstance
  have h2 : IsIso (T.map f) := h1
  exact (hη f).isIso_fst_of_isIso

lemma T_preserves_equalizers (T : Monad (Cᵒᵖ ⥤ Type u))
    (hc : ∀ (J : Type u) [SmallCategory J] [IsConnected J], PreservesLimitsOfShape J T.toFunctor) :
    PreservesLimitsOfShape WalkingParallelPair T.toFunctor := by
  have e := ULiftHomULiftCategory.equiv.{u, u} WalkingParallelPair
  haveI : IsConnected (ULiftHom.{u} (ULift.{u} WalkingParallelPair)) := isConnected_of_equivalent e
  haveI := hc (ULiftHom.{u} (ULift.{u} WalkingParallelPair))
  exact preservesLimitsOfShape_of_equiv e.symm T.toFunctor

end OMA.MO418389

open OMA.MO418389 CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_418389.main := by
  intro C _ T hc hη _
  have := free_reflectsIsomorphisms T hη
  have := T_preserves_equalizers T hc
  have hiso : T.free ⋙ T.forget ≅ T.toFunctor := NatIso.ofComponents (fun X => Iso.refl _) (fun f =>
    (Category.comp_id _).trans (Category.id_comp _).symm)
  have : Comonad.HasEqualizerOfIsCosplitPair T.free := ⟨fun f g _ => inferInstance⟩
  have : Comonad.PreservesLimitOfIsCosplitPair T.free := ⟨fun {A B} f g _ => by
    haveI : PreservesLimit (parallelPair f g) (T.free ⋙ T.forget) :=
      preservesLimit_of_natIso _ hiso.symm
    exact preservesLimit_of_reflects_of_preserves T.free T.forget⟩
  exact (Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms T.adj).eqv
