import OMAStatements.S_mo_418389

/-!
# Comonadicity over algebras of a strongly cartesian monad on a presheaf category

We prove `OMA.S_mo_418389.main`: for a small category `C` and a monad `T` on
`Cᵒᵖ ⥤ Type _`, if `T` preserves small connected limits and every naturality square
of `T.η` is a pullback square, then `Comonad.comparison T.adj` is an equivalence.
By Beck's comonadicity theorem
(`Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms`),
it suffices that `T.free` reflects isomorphisms (using cartesianness of `T.η`) and
preserves equalizers (since `WalkingParallelPair` is connected and `T.forget`
creates all limits).
-/

open CategoryTheory CategoryTheory.Limits OMA.S_mo_418389

namespace OMA.P_mo_418389

private lemma walkingParallelPair_isConnected : IsConnected WalkingParallelPair := by
  have : Nonempty WalkingParallelPair := ⟨WalkingParallelPair.zero⟩
  refine IsConnected.of_any_functor_const_on_obj fun F j j' => ?_
  have h01 : F.obj .zero = F.obj .one :=
    Discrete.ext (Discrete.eq_of_hom (F.map WalkingParallelPairHom.left))
  rcases j with _ | _ <;> rcases j' with _ | _
  · rfl
  · exact h01
  · exact h01.symm
  · rfl

end OMA.P_mo_418389

/-- Proof of `OMA.S_mo_418389.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_418389.main := by
  intro C _ T hConn hη _
  have : IsConnected WalkingParallelPair := OMA.P_mo_418389.walkingParallelPair_isConnected
  have : IsConnected (AsSmall WalkingParallelPair) :=
    isConnected_of_equivalent AsSmall.equiv
  have : PreservesLimitsOfShape (AsSmall WalkingParallelPair) T.toFunctor :=
    hConn (AsSmall WalkingParallelPair)
  have : PreservesLimitsOfShape WalkingParallelPair T.toFunctor :=
    preservesLimitsOfShape_of_equiv AsSmall.equiv.symm T.toFunctor
  have heq : T.free ⋙ T.forget = T.toFunctor :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
      change T.map f = eqToHom rfl ≫ T.map f ≫ eqToHom rfl
      simp)
  have : PreservesLimitsOfShape WalkingParallelPair (T.free ⋙ T.forget) := by
    rw [heq]
    infer_instance
  have : PreservesLimitsOfShape WalkingParallelPair T.free :=
    preservesLimitsOfShape_of_reflects_of_preserves T.free T.forget
  have : T.free.ReflectsIsomorphisms := by
    refine ⟨fun {X Y} f hf => ?_⟩
    have : IsIso (T.map f) := inferInstanceAs (IsIso (T.forget.map (T.free.map f)))
    exact (hη f).isIso_fst_of_isIso
  have : Comonad.PreservesLimitOfIsCoreflexivePair T.free :=
    ⟨fun _ _ _ => inferInstance⟩
  exact (Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms T.adj).eqv
