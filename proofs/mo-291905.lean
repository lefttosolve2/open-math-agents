import OMAStatements.S_mo_291905

open OMA.S_mo_291905
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

namespace OMA.P_mo_291905

universe a b c

lemma invert_limit {I : Type b} [Category.{c} I]
    {D E : I ⥤ SSet.{a}} [HasLimitsOfShape I SSet.{a}]
    [ModelCategory (I ⥤ SSet.{a})]
    (p : D ⟶ E) [Fibration p] [WeakEquivalence p]
    (hc : cofibrations (I ⥤ SSet.{a}) =
      (MorphismProperty.monomorphisms SSet.{a}).functorCategory I) :
    IsIso (simplicialWeakEquivalences.Q.map (limMap p)) := by
  apply simplicialWeakEquivalences.Q_inverts
  refine ⟨{ Z := limit D, i := 𝟙 _, p := limMap p, fac := Category.id_comp _,
            hi := SSet.anodyneExtensions.of_isIso _, hp := ?_ }⟩
  intro A B f hf
  apply (constLimAdj.hasLiftingProperty_iff f p).1
  have h : trivialFibrations (I ⥤ SSet.{a}) p := mem_trivialFibrations p
  rw [← cofibrations_rlp] at h
  apply h
  rw [hc]
  intro j
  exact hf

lemma fibrant_image {C D : Type*} [Category* C] [Category* D]
    [ModelCategory C] [ModelCategory D] (F : C ⥤ D)
    (hF : IsRightQuillen F) (A : C) [IsFibrant A] :
    IsFibrant (F.obj A) := by
  letI : F.IsRightAdjoint := hF.1
  haveI : Fibration (F.map (terminal.from A)) :=
    ⟨hF.2.1 _ (mem_fibrations (terminal.from A))⟩
  rw [isFibrant_iff_of_isTerminal (F.map (terminal.from A))
    (isLimitOfHasTerminalOfPreservesLimit F)]
  infer_instance

end OMA.P_mo_291905

open OMA.P_mo_291905

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_291905.main := by
  intro I _ _ _ hB hS hQ X
  let F := (Functor.whiskeringRight I _ _).obj diagonal
  let Y := F.obj X
  let R := FibrantObject.HoCat.resolutionObj X
  let Z := F.obj R
  let T := FibrantObject.HoCat.resolutionObj Y
  let i : Y ⟶ Z := F.map (FibrantObject.HoCat.iResolutionObj X)
  let j : Y ⟶ T := FibrantObject.HoCat.iResolutionObj Y
  haveI : IsFibrant Z := fibrant_image F hQ R
  haveI : IsFibrant T := inferInstanceAs (IsFibrant (FibrantObject.HoCat.resolutionObj Y))
  haveI : Cofibration j := inferInstanceAs (Cofibration (FibrantObject.HoCat.iResolutionObj Y))
  haveI : WeakEquivalence j := inferInstanceAs (WeakEquivalence (FibrantObject.HoCat.iResolutionObj Y))
  haveI : WeakEquivalence i := by
    rw [weakEquivalence_iff, hS.2]
    have h := mem_weakEquivalences (FibrantObject.HoCat.iResolutionObj X)
    rw [hB.2] at h
    intro k
    exact h k
  have sq : CommSq i j (terminal.from Z) (terminal.from T) := ⟨by simp⟩
  let f : T ⟶ Z := sq.lift
  haveI : WeakEquivalence f := weakEquivalence_of_precomp_of_fac sq.fac_left
  obtain ⟨b⟩ : Nonempty (FibrantBrownFactorization f) := inferInstance
  haveI : Fibration b.p := ⟨b.hp⟩
  haveI : IsIso (simplicialWeakEquivalences.Q.map (limMap b.p)) :=
    invert_limit b.p hS.1
  haveI : IsIso (simplicialWeakEquivalences.Q.map (limMap b.r)) :=
    invert_limit b.r hS.1
  haveI : PreservesLimit R diagonal := by unfold diagonal; infer_instance
  change Nonempty (simplicialWeakEquivalences.Q.obj (diagonal.obj (limit R)) ≅
    simplicialWeakEquivalences.Q.obj (limit T))
  exact ⟨simplicialWeakEquivalences.Q.mapIso (preservesLimitIso diagonal R) ≪≫
    (asIso (simplicialWeakEquivalences.Q.map (limMap b.p))).symm ≪≫
    asIso (simplicialWeakEquivalences.Q.map (limMap b.r))⟩
