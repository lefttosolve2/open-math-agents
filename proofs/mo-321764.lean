import OMAStatements.S_mo_321764
namespace SmoothSubalgebra
variable (k K : Type*) [Field k] [Field K] [Algebra k K] [PerfectField k]

lemma exists_smooth (E : Finset K) :
    ∃ A : Subalgebra k K, (E : Set K) ⊆ (A : Set K) ∧ Algebra.Smooth k A := by
  classical
  let A0 : Subalgebra k K := Algebra.adjoin k (E : Set K)
  letI : Algebra.FiniteType k A0 :=
    (Subalgebra.fg_iff_finiteType A0).mp (Subalgebra.fg_adjoin_finset E)
  letI : Algebra.FinitePresentation k A0 := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let F0 := Localization.AtPrime (⊥ : Ideal A0)
  have hm : (⊥ : Ideal A0).primeCompl=nonZeroDivisors A0 := by
    ext x
    simp [mem_nonZeroDivisors_iff_ne_zero]
  letI : IsFractionRing A0 F0 := by
    change IsLocalization (nonZeroDivisors A0) F0
    rw [←hm]
    infer_instance
  letI : Field F0 := IsFractionRing.toField A0
  letI : Algebra.EssFiniteType A0 F0 :=
    .of_isLocalization F0 (⊥ : Ideal A0).primeCompl
  letI : Algebra.EssFiniteType k F0 := .comp k A0 F0
  letI : Algebra.IsSmoothAt k (⊥ : Ideal A0) := inferInstance
  obtain ⟨f,hf,hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal A0)
  have hf0 : f≠0 := by simpa using hf
  have hu : IsUnit (A0.val f) := isUnit_iff_ne_zero.mpr (by
    intro h
    exact hf0 (Subtype.ext h))
  let g : Localization.Away f →ₐ[k] K :=
    IsLocalization.Away.liftAlgHom (f := A0.val) f hu
  have hg : Function.Injective g := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers f) g.toRingHom).mpr
    intro a b
    constructor
    · intro h
      exact congrArg g h
    · intro h
      have hab : (a : K)=(b : K) := by
        simpa [g,IsLocalization.Away.liftAlgHom] using h
      exact congrArg (algebraMap A0 (Localization.Away f)) (Subtype.ext hab)
  letI : Algebra.Smooth k (Localization.Away f) := hsm
  refine ⟨g.range,?_,Algebra.Smooth.of_equiv (AlgEquiv.ofInjective g hg)⟩
  intro x hx
  let a : A0 := ⟨x,Algebra.subset_adjoin hx⟩
  refine ⟨algebraMap A0 (Localization.Away f) a,?_⟩
  simp [g,IsLocalization.Away.liftAlgHom,a]
end SmoothSubalgebra

theorem OMA.solution : type_of% @OMA.S_mo_321764.main := by
  intro k K _ _ _ _ _ E
  exact SmoothSubalgebra.exists_smooth k K E
