import OMAStatements.S_mo_190931

namespace OMA.X_mo_190931

open OMA.S_mo_190931 TensorProduct

universe u

variable {A : Type u} [CommRing A]

lemma ker_comp_field {K L : Type u} [Field K] [Field L] (f : A →+* K) (i : K →+* L) :
    RingHom.ker (i.comp f) = RingHom.ker f := by
  ext a
  simp [RingHom.mem_ker]

noncomputable def residuePoint (P : Ideal A) [P.IsPrime] : Point A :=
  ⟨FractionRing (A ⧸ P), (algebraMap (A ⧸ P) (FractionRing (A ⧸ P))).comp (Ideal.Quotient.mk P)⟩

lemma ker_residuePoint (P : Ideal A) [P.IsPrime] : RingHom.ker (residuePoint P).map = P := by
  ext a
  show a ∈ RingHom.ker ((algebraMap (A ⧸ P) (FractionRing (A ⧸ P))).comp (Ideal.Quotient.mk P)) ↔ a ∈ P
  rw [RingHom.mem_ker, RingHom.comp_apply,
    map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ P) (FractionRing (A ⧸ P))),
    Ideal.Quotient.eq_zero_iff_mem]

lemma exists_lift (P : Ideal A) [P.IsPrime] (x : Point A) (hx : RingHom.ker x.map = P) :
    ∃ i : (residuePoint P).K →+* x.K, i.comp (residuePoint P).map = x.map := by
  subst hx
  show ∃ i : FractionRing (A ⧸ RingHom.ker x.map) →+* x.K,
    i.comp ((algebraMap (A ⧸ RingHom.ker x.map) (FractionRing (A ⧸ RingHom.ker x.map))).comp
      (Ideal.Quotient.mk (RingHom.ker x.map))) = x.map
  refine ⟨IsFractionRing.lift (RingHom.kerLift_injective x.map), ?_⟩
  ext a
  simp only [RingHom.comp_apply]
  rw [IsFractionRing.lift_algebraMap]
  rfl

lemma common_ext {k K1 K2 : Type u} [Field k] [Field K1] [Field K2] (i1 : k →+* K1) (i2 : k →+* K2) :
    ∃ (L : Type u) (_ : Field L) (j1 : K1 →+* L) (j2 : K2 →+* L), j1.comp i1 = j2.comp i2 := by
  letI := i1.toAlgebra
  letI := i2.toAlgebra
  haveI : Nontrivial (K1 ⊗[k] K2) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left k K1 K2 i2.injective
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (K1 ⊗[k] K2)
  refine ⟨(K1 ⊗[k] K2) ⧸ M, Ideal.Quotient.field M,
    (Ideal.Quotient.mk M).comp (Algebra.TensorProduct.includeLeft : K1 →ₐ[k] K1 ⊗[k] K2).toRingHom,
    (Ideal.Quotient.mk M).comp (Algebra.TensorProduct.includeRight : K2 →ₐ[k] K1 ⊗[k] K2).toRingHom, ?_⟩
  ext a
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  have e1 : i1 a = algebraMap k K1 a := rfl
  have e2 : i2 a = algebraMap k K2 a := rfl
  rw [e1, e2, AlgHom.commutes, AlgHom.commutes]

lemma exists_common_target (x y : Point A) (h : RingHom.ker x.map = RingHom.ker y.map) :
    commonTarget x y := by
  haveI : (RingHom.ker x.map).IsPrime := RingHom.ker_isPrime _
  obtain ⟨i1, hi1⟩ := exists_lift (RingHom.ker x.map) x rfl
  obtain ⟨i2, hi2⟩ := exists_lift (RingHom.ker x.map) y h.symm
  obtain ⟨Lf, hL, j1, j2, hj⟩ := common_ext i1 i2
  refine ⟨@Point.mk A _ Lf hL (j1.comp x.map), j1, j2, rfl, ?_⟩
  show j2.comp y.map = j1.comp x.map
  rw [← hi2, ← RingHom.comp_assoc, ← hj, RingHom.comp_assoc, hi1]

end OMA.X_mo_190931

open OMA.S_mo_190931 OMA.X_mo_190931 in
theorem OMA.solution : type_of% @OMA.S_mo_190931.main := by
  intro A _
  refine ⟨fun x y => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · rintro ⟨z, i, j, hi, hj⟩
    rw [← hi, ← hj, ker_comp_field, ker_comp_field]
  · intro h
    haveI : (RingHom.ker x.map).IsPrime := RingHom.ker_isPrime _
    obtain ⟨i, hi⟩ := exists_lift (RingHom.ker x.map) x rfl
    obtain ⟨j, hj⟩ := exists_lift (RingHom.ker x.map) y h.symm
    exact ⟨residuePoint (RingHom.ker x.map), i, j, hi, hj⟩
  · rintro ⟨z, i, j, hi, hj⟩
    rw [← ker_comp_field x.map i, ← ker_comp_field y.map j, hi, hj]
  · exact exists_common_target x y
  · let F : Quotient (kernelSetoid A) → PrimeSpectrum A :=
      Quotient.lift (fun x : Point A => (⟨RingHom.ker x.map, RingHom.ker_isPrime _⟩ : PrimeSpectrum A))
        (by
          intro a b hab
          have : RingHom.ker a.map = RingHom.ker b.map := hab
          exact PrimeSpectrum.ext this)
    have hF : Function.Bijective F := by
      constructor
      · intro a b
        refine Quotient.inductionOn₂ a b ?_
        intro x y hxy
        apply Quotient.sound
        show RingHom.ker x.map = RingHom.ker y.map
        exact congrArg PrimeSpectrum.asIdeal hxy
      · intro P
        haveI := P.isPrime
        refine ⟨Quotient.mk _ (residuePoint P.asIdeal), ?_⟩
        exact PrimeSpectrum.ext (ker_residuePoint P.asIdeal)
    exact ⟨Equiv.ofBijective F hF, fun x => rfl⟩
