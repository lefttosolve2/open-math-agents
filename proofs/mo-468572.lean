import OMAStatements.S_mo_468572

namespace OMA.P_mo_468572

open WeakDual

private lemma quotient_isUnit_of_ne_zero {A : Type*} [CommRing A] {I : Ideal A}
    (hI : I.IsMaximal) {b : A ⧸ I} (hb : b ≠ 0) : IsUnit b := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  have ha : a ∉ I := by
    intro hmem
    exact hb (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  have htop : I ⊔ Ideal.span {a} = ⊤ := by
    by_contra hntop
    have heq : I = I ⊔ Ideal.span {a} := hI.eq_of_le hntop le_sup_left
    have hamem : a ∈ I := by
      rw [heq]
      exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton a))
    exact ha hamem
  have h1 : (1 : A) ∈ I ⊔ Ideal.span {a} := htop ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨u, hu, v, hv, huv⟩ := h1
  rw [Ideal.mem_span_singleton] at hv
  obtain ⟨r, rfl⟩ := hv
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I r) ?_
  have hmk : Ideal.Quotient.mk I u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu
  have hadd := congrArg (Ideal.Quotient.mk I) huv
  rw [map_add, map_mul, hmk, zero_add, map_one] at hadd
  exact hadd

private lemma exists_character_of_isMaximal {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {I : Ideal A} (hI : I.IsMaximal) :
    ∃ φ : characterSpace ℂ A, RingHom.ker φ = I := by
  have : IsClosed (I : Set A) := hI.isClosed
  have : Nontrivial (A ⧸ I) := ⟨⟨1, 0, fun h =>
    hI.ne_top ((Ideal.eq_top_iff_one I).mpr (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h)))⟩⟩
  have hbij : Function.Bijective (Algebra.ofId ℂ (A ⧸ I)) := by
    constructor
    · exact (Algebra.ofId ℂ (A ⧸ I)).toRingHom.injective
    · intro b
      obtain ⟨z, hz⟩ := spectrum.nonempty b
      rw [spectrum.mem_iff] at hz
      have hsub : algebraMap ℂ (A ⧸ I) z - b = 0 := by
        by_contra hne
        exact hz (quotient_isUnit_of_ne_zero hI hne)
      exact ⟨z, sub_eq_zero.mp hsub⟩
  let e : ℂ ≃ₐ[ℂ] (A ⧸ I) := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ I)) hbij
  let ψ : A →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I)
  refine ⟨CharacterSpace.equivAlgHom.symm ψ, ?_⟩
  ext x
  rw [RingHom.mem_ker]
  change ψ x = 0 ↔ x ∈ I
  simp only [ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk]
  rw [map_eq_zero_iff e.symm e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

private lemma ringHom_eq_of_ker_eq {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    {I : Ideal A} (φ₁ φ₂ : characterSpace ℂ A)
    (h1 : RingHom.ker φ₁ = I) (h2 : RingHom.ker φ₂ = I) : φ₁ = φ₂ := by
  ext x
  let ψ₁ : A →ₐ[ℂ] ℂ := CharacterSpace.toAlgHom φ₁
  let ψ₂ : A →ₐ[ℂ] ℂ := CharacterSpace.toAlgHom φ₂
  have hx : x - (φ₁ x) • (1 : A) ∈ I := by
    rw [← h1, RingHom.mem_ker]
    change ψ₁ (x - (φ₁ x) • (1 : A)) = 0
    simp [ψ₁, map_sub, Algebra.smul_def]
  have hx2 : ψ₂ (x - (φ₁ x) • (1 : A)) = 0 := by
    change x - (φ₁ x) • (1 : A) ∈ RingHom.ker φ₂
    rw [h2]
    exact hx
  simp only [ψ₂, map_sub, Algebra.smul_def, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, mul_one, sub_eq_zero] at hx2
  exact hx2.symm

/-- In any complex commutative Banach algebra, the spectrum of every element `x` equals the set
of values `{φ x | φ ∈ Hom_ℂ(A, ℂ)}`, and maximal ideals correspond bijectively via kernels to
characters `φ : characterSpace ℂ A` (by Gelfand-Mazur via `spectrum.nonempty` on `A ⧸ I`). -/
theorem solution_main : type_of% @OMA.S_mo_468572.main := by
  intro A _ _ _
  have hmax : ∀ I : Ideal A, I.IsMaximal ↔ ∃! φ : characterSpace ℂ A, RingHom.ker φ = I := by
    intro I
    constructor
    · intro hI
      obtain ⟨φ, hφ⟩ := exists_character_of_isMaximal hI
      refine ⟨φ, hφ, fun φ' hφ' => ringHom_eq_of_ker_eq φ' φ hφ' hφ⟩
    · rintro ⟨φ, hφ, -⟩
      subst hφ
      let ψ : A →ₐ[ℂ] ℂ := CharacterSpace.toAlgHom φ
      have hsurj : Function.Surjective (ψ : A →+* ℂ) := by
        intro z
        refine ⟨z • (1 : A), ?_⟩
        simp [Algebra.smul_def]
      exact RingHom.ker_isMaximal_of_surjective (ψ : A →+* ℂ) hsurj
  refine ⟨fun x z => ?_, hmax⟩
  constructor
  · intro hz
    rw [spectrum.mem_iff] at hz
    have hne_top : Ideal.span {algebraMap ℂ A z - x} ≠ ⊤ := by
      rwa [Ne, Ideal.span_singleton_eq_top]
    obtain ⟨I, hI_max, hle⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap ℂ A z - x}) hne_top
    obtain ⟨φ, hφ, -⟩ := (hmax I).mp hI_max
    let ψ : A →ₐ[ℂ] ℂ := CharacterSpace.toAlgHom φ
    refine ⟨ψ, ?_⟩
    have hmem : algebraMap ℂ A z - x ∈ RingHom.ker φ := by
      rw [hφ]
      exact hle (Ideal.subset_span (Set.mem_singleton _))
    rw [RingHom.mem_ker] at hmem
    change ψ (algebraMap ℂ A z - x) = 0 at hmem
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hmem
    exact hmem.symm
  · rintro ⟨φ, rfl⟩
    rw [spectrum.mem_iff]
    intro hunit
    have h0 := hunit.map (φ : A →+* ℂ)
    have hzero : (φ : A →+* ℂ) (algebraMap ℂ A (φ x) - x) = 0 := by
      change φ (algebraMap ℂ A (φ x) - x) = 0
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    rw [hzero] at h0
    exact not_isUnit_zero h0

end OMA.P_mo_468572

theorem OMA.solution : type_of% @OMA.S_mo_468572.main :=
  OMA.P_mo_468572.solution_main
