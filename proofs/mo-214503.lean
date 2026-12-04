import OMAStatements.S_mo_214503

open OMA.S_mo_214503 CategoryTheory AlgebraicGeometry Set
theorem OMA.solution : type_of% @OMA.S_mo_214503.main := by
  classical
  intro X p j₀ j₁ _ _ hproj hcover hdis
  have hor : origin ≫ lineProjection = 𝟙 base := by
    apply Spec.homEquiv.injective
    change Spec.preimage _ = Spec.preimage _
    ext n
    simp
  refine ⟨origin ≫ j₀, ⟨by rw [Category.assoc,hproj,hor], rfl⟩, ?_⟩
  rintro s ⟨_,hs⟩
  let q : Spec (CommRingCat.of ℚ) := (⊥ : PrimeSpectrum ℚ)
  have hq : generic q = (⊥ : PrimeSpectrum ℤ) := by
    apply PrimeSpectrum.ext
    ext z
    change (z : ℚ) ∈ (⊥ : Ideal ℚ) ↔ z ∈ (⊥ : Ideal ℤ)
    simp
  have hnot : s (generic q) ∉ range j₁ := by
    apply Set.disjoint_left.mp hdis
    refine ⟨q,?_⟩
    exact congrArg (fun f => (f : Spec (CommRingCat.of ℚ) ⟶ X) q) hs.symm
  have hr : range s ⊆ range j₀ := by
    rintro _ ⟨x,rfl⟩
    have hcov : s x ∈ range j₀ ∪ range j₁ := by rw [hcover]; trivial
    refine hcov.resolve_right ?_
    intro hx
    apply hnot
    rw [hq]
    have hsp := (PrimeSpectrum.le_iff_specializes (⊥ : PrimeSpectrum ℤ) x).mp bot_le
    exact (hsp.map s.continuous).mem_open (IsOpenImmersion.isOpen_range j₁) hx
  let t := IsOpenImmersion.lift j₀ s hr
  have ht : t ≫ j₀ = s := IsOpenImmersion.lift_fac _ _ _
  have hgen : generic ≫ t = generic ≫ origin := by
    apply (cancel_mono j₀).mp
    simpa only [Category.assoc, ht] using hs
  have he : t = origin := by
    apply Spec.homEquiv.injective
    change Spec.preimage t = Spec.preimage origin
    have h := congrArg Spec.preimage hgen
    rw [Spec.preimage_comp,Spec.preimage_comp] at h
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    apply (Int.cast_injective (α := ℚ))
    simpa [generic,CommRingCat.comp_apply] using congrArg (fun f => (f : CommRingCat.of (Polynomial ℤ) ⟶ CommRingCat.of ℚ) z) h
  rw [← ht,he]
