import OMAStatements.S_mo_257791
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.Morphisms.Proper

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace OMA.MO257791

noncomputable section

variable {A B : Type*} [CommRing A] [CommRing B]

private def quotEquiv (e : A ≃+* B) (I : Ideal A) (J : Ideal B)
    (h : J = I.map e.toRingHom) (n : ℕ) : A ⧸ I ^ n ≃+* B ⧸ J ^ n :=
  Ideal.quotientEquiv _ _ e (by rw [h, Ideal.map_pow]; rfl)

private def component (e : A ≃+* B) (I : Ideal A) (J : Ideal B)
    (h : J = I.map e.toRingHom) (n : ℕ) : AdicCompletion I A →+* B ⧸ J ^ n :=
  (quotEquiv e I J h n).toRingHom.comp (AdicCompletion.evalₐ I n).toRingHom

private theorem component_compatible (e : A ≃+* B) (I : Ideal A) (J : Ideal B)
    (h : J = I.map e.toRingHom) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow J hmn).comp (component e I J h n) = component e I J h m := by
  ext x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  have hna : AdicCompletion.eval I A n x =
      Ideal.Quotient.mk (I ^ n • (⊤ : Ideal A)) a := by
    rw [← AdicCompletion.factor_evalₐ_eq_eval I x (by simp), ← ha]
    rfl
  have hma : AdicCompletion.eval I A m x =
      Ideal.Quotient.mk (I ^ m • (⊤ : Ideal A)) a := by
    change x.val m = _
    rw [← AdicCompletion.transitionMap_comp_eval_apply I A hmn x]
    change AdicCompletion.transitionMap I A hmn (AdicCompletion.eval I A n x) = _
    rw [hna]
    rfl
  have hm : AdicCompletion.evalₐ I m x = Ideal.Quotient.mk (I ^ m) a := by
    rw [← AdicCompletion.factor_eval_eq_evalₐ I x (by simp), hma]
    rfl
  simp [component, quotEquiv, ← ha, hm]

private def inducedCompletionMap (e : A ≃+* B) (I : Ideal A) (J : Ideal B)
    (h : J = I.map e.toRingHom) : AdicCompletion I A →+* AdicCompletion J B :=
  AdicCompletion.liftRingHom J (component e I J h) (component_compatible e I J h)

private theorem eval_inducedCompletionMap (e : A ≃+* B) (I : Ideal A) (J : Ideal B)
    (h : J = I.map e.toRingHom) (n : ℕ) (x : AdicCompletion I A) :
    AdicCompletion.evalₐ J n (inducedCompletionMap e I J h x) =
      quotEquiv e I J h n (AdicCompletion.evalₐ I n x) := by
  exact AdicCompletion.evalₐ_liftRingHom J _ (component_compatible e I J h) n x

private def completionEquiv (e : A ≃+* B) (I : Ideal A) (J : Ideal B)
    (h : J = I.map e.toRingHom) : AdicCompletion I A ≃+* AdicCompletion J B := by
  have h' : I = J.map e.symm.toRingHom := by
    rw [h, Ideal.map_map]
    change I = I.map ((e.symm : B →+* A).comp (e : A →+* B))
    rw [e.symm_comp, Ideal.map_id]
  refine { inducedCompletionMap e I J h with
    invFun := inducedCompletionMap e.symm J I h'
    left_inv := ?_, right_inv := ?_ }
  · intro x
    apply AdicCompletion.ext_evalₐ
    intro n
    change AdicCompletion.evalₐ I n
      (inducedCompletionMap e.symm J I h' (inducedCompletionMap e I J h x)) = _
    rw [eval_inducedCompletionMap, eval_inducedCompletionMap]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
    rw [← ha]
    simp [quotEquiv]
  · intro x
    apply AdicCompletion.ext_evalₐ
    intro n
    change AdicCompletion.evalₐ J n
      (inducedCompletionMap e I J h (inducedCompletionMap e.symm J I h' x)) = _
    rw [eval_inducedCompletionMap, eval_inducedCompletionMap]
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)
    rw [← hb]
    simp [quotEquiv]

private theorem completionEquiv_algebraMap (e : A ≃+* B) (I : Ideal A) (J : Ideal B)
    (h : J = I.map e.toRingHom) (a : A) :
    completionEquiv e I J h (algebraMap A _ a) = algebraMap B _ (e a) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  change AdicCompletion.evalₐ J n (inducedCompletionMap e I J h (algebraMap A _ a)) = _
  rw [eval_inducedCompletionMap]
  simp [quotEquiv]

private abbrev target := Spec (CommRingCat.of ℤ)
private def openPart : target.Opens := PrimeSpectrum.basicOpen (2 : ℤ)

private theorem openPart_not_finite : ¬ IsFinite openPart.ι := by
  intro finite
  have hclosed : IsClosed (Set.range openPart.ι) := openPart.ι.isClosedMap.isClosed_range
  rw [Scheme.Opens.range_ι] at hclosed
  let U : Set (PrimeSpectrum ℤ) := PrimeSpectrum.basicOpen (2 : ℤ)
  have hclosedU : IsClosed U := hclosed
  have hgeneric : (⊥ : PrimeSpectrum ℤ) ∈ U := by
    change (2 : ℤ) ∉ (⊥ : Ideal ℤ)
    norm_num
  have hsubset : ({(⊥ : PrimeSpectrum ℤ)} : Set (PrimeSpectrum ℤ)) ⊆ U :=
    Set.singleton_subset_iff.mpr hgeneric
  have hclosure := closure_minimal hsubset hclosedU
  rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.asIdeal_bot,
    PrimeSpectrum.zeroLocus_bot] at hclosure
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let point : PrimeSpectrum ℤ := PrimeSpectrum.comap (Int.castRingHom (ZMod 2)) ⊥
  have hp : point ∈ U := hclosure (Set.mem_univ _)
  change (2 : ℤ) ∉ point.asIdeal at hp
  apply hp
  change (2 : ZMod 2) = 0
  exact ZMod.natCast_self 2

end

end OMA.MO257791

open OMA.MO257791 in
theorem OMA.solution : type_of% @OMA.S_mo_257791.main := by
  have hdiag : IsIso (pullback.diagonal openPart.ι) :=
    (pullback.isIso_diagonal_iff openPart.ι).mpr inferInstance
  refine ⟨openPart, target, openPart.ι, inferInstance, inferInstance, ?_, openPart_not_finite⟩
  intro x
  let A := (target.presheaf.stalk (openPart.ι x)).carrier
  let B := ((openPart : Scheme).presheaf.stalk x).carrier
  let e : A ≃+* B := RingEquiv.ofBijective (openPart.ι.stalkMap x).hom
    (ConcreteCategory.bijective_of_isIso (openPart.ι.stalkMap x))
  have hm : maximalIdeal B = (maximalIdeal A).map e.toRingHom := by
    rw [← IsLocalRing.maximalIdeal_comap (openPart.ι.stalkMap x).hom]
    change maximalIdeal B = (Ideal.comap e.toRingHom (maximalIdeal B)).map e.toRingHom
    exact (Ideal.map_comap_of_surjective e.toRingHom e.surjective _).symm
  exact ⟨completionEquiv e _ _ hm, completionEquiv_algebraMap e _ _ hm⟩
