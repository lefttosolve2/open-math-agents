import OMAStatements.S_mo_321764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321764.main := by
  intro k K _ _ _ _ _ E
  set B : Subalgebra k K := Algebra.adjoin k (E : Set K) with hBdef
  have hBft : Algebra.FiniteType k B := by
    refine ⟨?_⟩
    rw [Subalgebra.fg_top]
    exact ⟨E, rfl⟩
  have hBfp : Algebra.FinitePresentation k B := Algebra.FinitePresentation.of_finiteType.mp hBft
  -- generic point is in the smooth locus
  have hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B) ∈ Algebra.smoothLocus k B := by
    have : IsFractionRing B (Localization.AtPrime (⊥ : Ideal B)) := by
      simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal B).primeCompl)
    let : Field (Localization.AtPrime (⊥ : Ideal B)) := IsFractionRing.toField B
    have := Algebra.EssFiniteType.of_isLocalization (Localization.AtPrime (⊥ : Ideal B))
      (⊥ : Ideal B).primeCompl
    have := Algebra.EssFiniteType.comp k B (Localization.AtPrime (⊥ : Ideal B))
    show Algebra.FormallySmooth k (Localization.AtPrime (⊥ : Ideal B))
    exact Algebra.FormallySmooth.of_perfectField
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hf⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hgen Algebra.isOpen_smoothLocus
  have hsm : Algebra.Smooth k (Localization.Away f) :=
    Algebra.basicOpen_subset_smoothLocus_iff_smooth.mp hf
  have hf0 : f ≠ 0 := by
    intro h
    simp [h] at hxf
  have hfu : IsUnit (B.val f) := by
    simpa using hf0
  let ψ : Localization.Away f →+* K := IsLocalization.Away.lift f hfu
  let φ : Localization.Away f →ₐ[k] K :=
    { ψ with
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe]
        rw [IsScalarTower.algebraMap_apply k B (Localization.Away f)]
        simp [ψ, IsLocalization.Away.lift] }
  have hφ : Function.Injective φ := by
    show Function.Injective ψ
    simp only [ψ, IsLocalization.Away.lift]
    rw [IsLocalization.lift_injective_iff]
    intro x y
    have hinj : Function.Injective (algebraMap B (Localization.Away f)) :=
      IsLocalization.injective (Localization.Away f)
        (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
    constructor
    · intro h; rw [hinj h]
    · intro h
      have : x = y := Subtype.ext h
      rw [this]
  refine ⟨φ.range, ?_, ?_⟩
  · intro e he
    refine ⟨algebraMap B (Localization.Away f) ⟨e, Algebra.subset_adjoin he⟩, ?_⟩
    simp [φ, ψ, IsLocalization.Away.lift]
  · exact Algebra.Smooth.of_equiv (AlgEquiv.ofInjective φ hφ)

