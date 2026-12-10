import OMAStatements.S_mo_38034

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TensorProduct

noncomputable section

namespace MO38034

/-- The polynomial ring `𝔽₂[x]`, viewed as an algebra over `𝔽₂[t]` via `t ↦ x²`. -/
def A : Type := (ZMod 2)[X]

instance : CommRing A := inferInstanceAs (CommRing (ZMod 2)[X])
instance : IsDomain A := inferInstanceAs (IsDomain (ZMod 2)[X])
instance : Algebra (ZMod 2)[X] A := (expand (ZMod 2) 2).toRingHom.toAlgebra

/-- The identification of `A` with the polynomial ring. -/
def ofP : (ZMod 2)[X] →+* A := RingHom.id _

def xx : A := ofP X

lemma algebraMap_def (q : (ZMod 2)[X]) :
    algebraMap (ZMod 2)[X] A q = ofP (expand (ZMod 2) 2 q) := rfl

lemma ofP_surj (f : A) : ∃ p : (ZMod 2)[X], ofP p = f := ⟨f, rfl⟩

lemma algebraMap_inj : Function.Injective (algebraMap (ZMod 2)[X] A) :=
  fun a b h => expand_injective (R := ZMod 2) (n := 2) (by norm_num) h

instance : FaithfulSMul (ZMod 2)[X] A :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr algebraMap_inj

instance : Module.IsTorsionFree (ZMod 2)[X] A := by
  infer_instance

lemma decomp (f : (ZMod 2)[X]) :
    ∃ g h : (ZMod 2)[X], f = expand (ZMod 2) 2 g + X * expand (ZMod 2) 2 h := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨g1, h1, e1⟩ := hp
    obtain ⟨g2, h2, e2⟩ := hq
    exact ⟨g1 + g2, h1 + h2, by rw [e1, e2]; simp only [map_add]; ring⟩
  | monomial n a =>
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact ⟨monomial m a, 0, by simp [expand_monomial, mul_comm]⟩
    · refine ⟨0, monomial m a, ?_⟩
      simp [expand_monomial, X_mul_monomial]
      ring_nf

instance : Module.Finite (ZMod 2)[X] A := by
  classical
  refine ⟨⟨{1, xx}, ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro f
  obtain ⟨p, rfl⟩ := ofP_surj f
  obtain ⟨g, h, e⟩ := decomp p
  have : ofP p = g • (1 : A) + h • xx := by
    rw [Algebra.smul_def, Algebra.smul_def, algebraMap_def, algebraMap_def, e, map_add, map_mul]
    simp [xx, mul_comm]
  have h1 : (1 : A) ∈ ((({1, xx} : Finset A)) : Set A) := by simp
  have h2 : xx ∈ ((({1, xx} : Finset A)) : Set A) := by simp
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ g (Submodule.subset_span h1))
    (Submodule.smul_mem _ h (Submodule.subset_span h2))

instance : Module.Flat (ZMod 2)[X] A := inferInstance

lemma xx_mul_xx : xx * xx = algebraMap (ZMod 2)[X] A X := by
  rw [algebraMap_def, expand_X, sq, map_mul]; rfl

lemma not_reduced : ¬ _root_.IsReduced (A ⊗[(ZMod 2)[X]] A) := by
  intro hred
  set e : A ⊗[(ZMod 2)[X]] A := xx ⊗ₜ[(ZMod 2)[X]] 1 - 1 ⊗ₜ[(ZMod 2)[X]] xx with he
  have key : (xx * xx) ⊗ₜ[(ZMod 2)[X]] (1 : A) = (1 : A) ⊗ₜ[(ZMod 2)[X]] (xx * xx) := by
    rw [xx_mul_xx, Algebra.algebraMap_eq_smul_one]
    exact TensorProduct.smul_tmul _ _ _
  have h2 : (2 : A ⊗[(ZMod 2)[X]] A) = 0 := by
    have h : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
    calc (2 : A ⊗[(ZMod 2)[X]] A) = algebraMap (ZMod 2)[X] (A ⊗[(ZMod 2)[X]] A) 2 :=
          (map_ofNat _ 2).symm
      _ = 0 := by rw [h, map_zero]
  have hz : ∀ z : A ⊗[(ZMod 2)[X]] A, z + z = 0 := fun z => by rw [← two_mul, h2, zero_mul]
  have hee : e * e = 0 := by
    simp only [he, sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, key]
    linear_combination hz (1 ⊗ₜ[(ZMod 2)[X]] (xx * xx)) - hz (xx ⊗ₜ[(ZMod 2)[X]] xx)
  have he0 : e = 0 := hred.eq_zero e ⟨2, by rw [pow_two]; exact hee⟩
  let _ : Algebra (ZMod 2)[X] (DualNumber (ZMod 2)) :=
    ((algebraMap (ZMod 2) (DualNumber (ZMod 2))).comp constantCoeff).toAlgebra
  have hcomm0 : ∀ r : (ZMod 2)[X], (aeval (0 : DualNumber (ZMod 2)) : (ZMod 2)[X] →ₐ[ZMod 2]
      DualNumber (ZMod 2)) (expand (ZMod 2) 2 r) =
      algebraMap (ZMod 2)[X] (DualNumber (ZMod 2)) r := by
    intro r
    rw [expand_aeval]
    simp [Algebra.algebraMap, aeval_def, eval₂_at_zero]
    rfl
  have hcomm1 : ∀ r : (ZMod 2)[X], (aeval (DualNumber.eps : DualNumber (ZMod 2)) :
      (ZMod 2)[X] →ₐ[ZMod 2] DualNumber (ZMod 2)) (expand (ZMod 2) 2 r) =
      algebraMap (ZMod 2)[X] (DualNumber (ZMod 2)) r := by
    intro r
    rw [expand_aeval, sq, DualNumber.eps_mul_eps]
    simp [Algebra.algebraMap, aeval_def, eval₂_at_zero]
    rfl
  let φ0 : A →ₐ[(ZMod 2)[X]] DualNumber (ZMod 2) :=
    { (aeval (0 : DualNumber (ZMod 2)) : (ZMod 2)[X] →ₐ[ZMod 2] DualNumber (ZMod 2)) with
      commutes' := hcomm0 }
  let φ1 : A →ₐ[(ZMod 2)[X]] DualNumber (ZMod 2) :=
    { (aeval (DualNumber.eps : DualNumber (ZMod 2)) :
        (ZMod 2)[X] →ₐ[ZMod 2] DualNumber (ZMod 2)) with
      commutes' := hcomm1 }
  have hΦ := congrArg (Algebra.TensorProduct.lift φ0 φ1 (fun a b => Commute.all _ _)) he0
  have h0 : φ0 xx = 0 := by
    show (aeval (0 : DualNumber (ZMod 2))) (X : (ZMod 2)[X]) = 0
    simp
  have h1 : φ1 xx = DualNumber.eps := by
    show (aeval (DualNumber.eps : DualNumber (ZMod 2))) (X : (ZMod 2)[X]) = _
    simp
  simp [he, h0, h1] at hΦ
  have := congrArg TrivSqZeroExt.snd hΦ
  simp at this

lemma finite_hom : (CommRingCat.ofHom (algebraMap (ZMod 2)[X] A)).hom.Finite :=
  inferInstanceAs (Module.Finite (ZMod 2)[X] A)

lemma fp_hom : (CommRingCat.ofHom (algebraMap (ZMod 2)[X] A)).hom.FinitePresentation :=
  RingHom.FinitePresentation.of_finiteType.mp (inferInstanceAs (Algebra.FiniteType (ZMod 2)[X] A))

lemma ff_hom : (CommRingCat.ofHom (algebraMap (ZMod 2)[X] A)).hom.FaithfullyFlat := by
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  refine ⟨?_, ?_⟩
  · exact inferInstanceAs (Module.Flat (ZMod 2)[X] A)
  · exact (PrimeSpectrum.comap_surjective_iff_injective_of_finite (R := (ZMod 2)[X]) (S := A)).mpr
      algebraMap_inj

end MO38034

end

open MO38034 in
theorem OMA.solution : type_of% @OMA.S_mo_38034.main := by
  have hff := (flat_and_surjective_SpecMap_iff _).mpr ff_hom
  have hfin : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2)[X] A))) :=
    (IsFinite.SpecMap_iff _).mpr finite_hom
  have hfp : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2)[X] A))) :=
    (LocallyOfFinitePresentation.SpecMap_iff _).mpr fp_hom
  have hft : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (ZMod 2)[X]))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hfl := hff.1
  have hsu := hff.2
  refine ⟨ZMod 2, inferInstance, Spec (CommRingCat.of (ZMod 2)[X]), Spec (CommRingCat.of A),
    Spec (CommRingCat.of A), Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2)[X] A)),
    Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2)[X] A)),
    Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (ZMod 2)[X])), inferInstance, inferInstance,
    inferInstance, hft, inferInstance, inferInstance, hsu, inferInstance, hfl, ?_⟩
  intro h
  have h2 : IsReduced (Spec (CommRingCat.of (A ⊗[(ZMod 2)[X]] A))) :=
    ObjectProperty.prop_of_iso _ (pullbackSpecIso (ZMod 2)[X] A A) h
  exact not_reduced ((affine_isReduced_iff _).mp h2)
