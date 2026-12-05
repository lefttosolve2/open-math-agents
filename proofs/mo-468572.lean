import OMAStatements.S_mo_468572

namespace OMA.P_mo_468572

open OMA.S_mo_468572 WeakDual

theorem solution : type_of% @OMA.S_mo_468572.main := by
  intro A _ _ _
  -- Helper: every maximal ideal I of a complete complex normed comm ring is closed,
  -- and A ⧸ I ≃ₐ[ℂ] ℂ via Gelfand-Mazur!
  have hmax_char : ∀ I : Ideal A, I.IsMaximal →
      ∃ φ : A →ₐ[ℂ] ℂ, RingHom.ker φ.toRingHom = I := by
    intro I hI
    have hI_closed : IsClosed (I : Set A) := by
      -- Closure of I is a proper ideal (cannot contain 1 since isOpen_isUnit)
      let J : Ideal A :=
        { carrier := closure (I : Set A)
          add_mem' := fun {a b} ha hb => by
            have h1 : (a, b) ∈ closure ((I : Set A) ×ˢ (I : Set A)) := by
              rw [closure_prod_eq]; exact ⟨ha, hb⟩
            have h2 : a + b ∈ closure ((fun p : A × A => p.1 + p.2) '' ((I : Set A) ×ˢ (I : Set A))) :=
              image_closure_subset_closure_image continuous_add ⟨(a, b), h1, rfl⟩
            exact closure_mono (by rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact I.add_mem hx hy) h2
          zero_mem' := subset_closure I.zero_mem
          smul_mem' := fun r {a} ha => by
            have hcont : Continuous (fun x : A => r * x) := continuous_const.mul continuous_id
            have h1 : r * a ∈ closure ((fun x : A => r * x) '' (I : Set A)) :=
              image_closure_subset_closure_image hcont ⟨a, ha, rfl⟩
            exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact I.mul_mem_left r hx) h1 }
      have hJ_ne_top : J ≠ ⊤ := by
        intro htop
        have h1_mem : (1 : A) ∈ closure (I : Set A) := by
          change (1 : A) ∈ J; rw [htop]; trivial
        have hopen : IsOpen {x : A | IsUnit x} := Units.isOpen
        obtain ⟨u, hu_unit, hu_I⟩ := mem_closure_iff.mp h1_mem _ hopen isUnit_one
        exact hI.ne_top (I.eq_top_of_isUnit_mem hu_I hu_unit)
      have hIJ : I = J := hI.eq_of_le hJ_ne_top subset_closure
      rw [hIJ]
      exact isClosed_closure
    let _ : IsClosed (I : Set A) := hI_closed
    let _ : Field (A ⧸ I) := Ideal.Quotient.field I
    let _ : NormedCommRing (A ⧸ I) := Ideal.Quotient.normedCommRing I
    let _ : NormedAlgebra ℂ (A ⧸ I) := Ideal.Quotient.normedAlgebra (𝕜 := ℂ) I
    have hunit : ∀ {a : A ⧸ I}, IsUnit a ↔ a ≠ 0 := fun {_} => isUnit_iff_ne_zero
    let e : (A ⧸ I) ≃ₐ[ℂ] ℂ := (NormedRing.algEquivComplexOfComplete hunit).symm
    let φ : A →ₐ[ℂ] ℂ := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I)
    refine ⟨φ, ?_⟩
    ext x
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, φ,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk,
      map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro x z
    constructor
    · intro hz
      rw [spectrum.mem_iff] at hz
      have hspan_ne : Ideal.span {algebraMap ℂ A z - x} ≠ ⊤ := by
        intro htop
        rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
        exact hz (isUnit_of_dvd_one htop)
      obtain ⟨I, hI_max, hle⟩ := Ideal.exists_le_maximal _ hspan_ne
      obtain ⟨φ, hker⟩ := hmax_char I hI_max
      refine ⟨φ, ?_⟩
      have hmem : algebraMap ℂ A z - x ∈ RingHom.ker φ.toRingHom := by
        rw [hker]
        exact hle (Ideal.subset_span rfl)
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub,
        AlgHom.commutes] at hmem
      exact (sub_eq_zero.mp hmem).symm
    · rintro ⟨φ, rfl⟩
      rw [spectrum.mem_iff]
      intro hunit
      have h0 : φ (algebraMap ℂ A (φ x) - x) = 0 := by
        simp [AlgHom.commutes]
      have hunit0 : IsUnit (0 : ℂ) := h0 ▸ hunit.map φ.toRingHom.toMonoidHom
      exact not_isUnit_zero hunit0
  · intro I
    constructor
    · intro hI
      obtain ⟨φ, hker⟩ := hmax_char I hI
      let ψ : characterSpace ℂ A := CharacterSpace.equivAlgHom.symm φ
      refine ⟨ψ, ?_, ?_⟩
      · ext x
        change (ψ : A → ℂ) x = 0 ↔ x ∈ I
        have hcoe : (ψ : A → ℂ) = φ := by
          have := CharacterSpace.equivAlgHom_coe ψ
          simp only [ψ, Equiv.apply_symm_apply] at this
          exact this.symm
        rw [hcoe, ← hker]
        rfl
      · intro ψ' hker'
        apply CharacterSpace.equivAlgHom.injective
        ext x
        have h1 : (CharacterSpace.equivAlgHom ψ') x = (ψ' : A → ℂ) x :=
          congrFun (CharacterSpace.equivAlgHom_coe ψ') x
        have h2 : (CharacterSpace.equivAlgHom ψ) x = φ x := by
          simp [ψ]
        rw [h1, h2]
        have hmem : x - algebraMap ℂ A (φ x) ∈ I := by
          rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
          simp [AlgHom.commutes]
        have hmem' : x - algebraMap ℂ A (φ x) ∈ RingHom.ker ψ' := by
          rw [hker']; exact hmem
        have h0 : (CharacterSpace.equivAlgHom ψ') (x - algebraMap ℂ A (φ x)) = 0 := by
          rw [CharacterSpace.equivAlgHom_coe ψ']; exact hmem'
        rw [map_sub, AlgHom.commutes] at h0
        have heq := sub_eq_zero.mp h0
        rw [CharacterSpace.equivAlgHom_coe ψ'] at heq
        exact heq
    · rintro ⟨φ, hker, _⟩
      let ψ : A →ₐ[ℂ] ℂ := CharacterSpace.equivAlgHom φ
      have hker_eq : I = RingHom.ker ψ.toRingHom := by
        rw [← hker]
        ext x
        change (φ : A → ℂ) x = 0 ↔ ψ x = 0
        rw [CharacterSpace.equivAlgHom_coe φ]
      rw [hker_eq]
      have hsurj : Function.Surjective ψ.toRingHom := fun z =>
        ⟨algebraMap ℂ A z, by simp [AlgHom.commutes]⟩
      exact RingHom.ker_isMaximal_of_surjective ψ.toRingHom hsurj

end OMA.P_mo_468572

theorem OMA.solution : type_of% @OMA.S_mo_468572.main :=
  OMA.P_mo_468572.solution
