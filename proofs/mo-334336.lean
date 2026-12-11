import OMAStatements.S_mo_334336

open Polynomial Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_334336.main := by
  refine ⟨fun K _ _ _ hK => ?_, ?_⟩
  · have hmax : ∀ a : K, (Ideal.span {X - C a} : Ideal K[X]).IsMaximal := fun a =>
      PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C a)
    let g : K → PrimeSpectrum K[X] := fun a => ⟨Ideal.span {X - C a}, (hmax a).isPrime⟩
    have hg : Function.Injective g := by
      intro a b h
      have h1 : (X - C a) ∈ (g b).asIdeal := by
        rw [← h]; exact Ideal.subset_span rfl
      rw [Ideal.mem_span_singleton] at h1
      have := Polynomial.eval_dvd (x := b) h1
      simp at this
      exact (sub_eq_zero.mp this).symm
    refine ⟨K, ⟨g, hg⟩, hK, ?_, ?_⟩
    · rw [dense_iff_closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
      have : PrimeSpectrum.vanishingIdeal (Set.range (⟨g, hg⟩ : K ↪ PrimeSpectrum K[X])) = ⊥ := by
        rw [eq_bot_iff]
        intro p hp
        rw [PrimeSpectrum.mem_vanishingIdeal] at hp
        rw [Ideal.mem_bot]
        apply Polynomial.funext
        intro a
        have h1 := hp (g a) ⟨a, rfl⟩
        simp only [g, Ideal.mem_span_singleton] at h1
        have := Polynomial.eval_dvd (x := a) h1
        simpa using this
      rw [this, PrimeSpectrum.zeroLocus_bot]
    · intro a
      rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
      exact hmax a
  · rintro ⟨I, f, hI, -, -⟩
    have h1 := Cardinal.lift_mk_le'.mpr ⟨f⟩
    have h2 : #(PrimeSpectrum ℂ[X]) ≤ #(ℂ[X]) := by
      refine Cardinal.mk_le_of_injective (f := fun p => Submodule.IsPrincipal.generator p.asIdeal) ?_
      intro p q h
      ext1
      rw [← Ideal.span_singleton_generator p.asIdeal, ← Ideal.span_singleton_generator q.asIdeal]
      simp only at h
      rw [h]
    have h3 : #(ℂ[X]) = 𝔠 := by
      rw [Polynomial.cardinalMk_eq_max, Cardinal.mk_complex]
      exact max_eq_left Cardinal.aleph0_le_continuum
    rw [h3] at h2
    have h4 := h1.trans (Cardinal.lift_le.mpr h2)
    rw [Cardinal.lift_continuum] at h4
    have h5 : #I ≤ 𝔠 := by simpa using h4
    exact absurd hI (not_lt.mpr h5)
