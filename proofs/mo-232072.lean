import OMAStatements.S_mo_232072
import Mathlib

/-!
Proof of the affine Chevalley theorem over `ℂ` by passing to prime spectra.

A point `x` of `ℂ^n` gives the prime `pt x` of polynomials vanishing at `x`. Constructible sets
of `ℂ^n` are exactly preimages under `pt` of constructible sets of the prime spectrum, the
polynomial map is dual to the ring map `phi P = aeval P`, and `comap (phi P) (pt x) = pt (P x)`.
Mathlib's Chevalley theorem for finitely presented ring maps gives a constructible image in the
spectrum, and the Nullstellensatz shows that every prime of a locally closed piece lying over a
point `pt y` can be replaced by a point `pt x` of the same piece with `P x = y`.
-/

namespace OMA.P_mo_232072
open OMA.S_mo_232072
open MvPolynomial PrimeSpectrum Topology

/-- The prime ideal of polynomials vanishing at a point, as a point of the prime spectrum. -/
noncomputable def pt {n : ℕ} (x : Fin n → ℂ) : PrimeSpectrum (MvPolynomial (Fin n) ℂ) :=
  ⟨RingHom.ker (eval x), RingHom.ker_isPrime _⟩

lemma mem_pt {n : ℕ} (x : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) :
    f ∈ (pt x).asIdeal ↔ eval x f = 0 :=
  RingHom.mem_ker

/-- The ring map dual to the polynomial map with components `P j`. -/
noncomputable def phi {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin n) ℂ :=
  (aeval P : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom

lemma eval_phi {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ)
    (b : MvPolynomial (Fin m) ℂ) :
    eval x (phi P b) = eval (fun j => eval x (P j)) b := by
  have h := comp_aeval_apply (R := ℂ) (f := P)
    (aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) b
  simpa [phi] using h

/-- Pulling back the point `pt x` along `phi P` gives the point `pt (P x)`. -/
lemma comap_pt {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    comap (phi P) (pt x) = pt (fun j => eval x (P j)) := by
  ext b
  rw [comap_asIdeal, Ideal.mem_comap, mem_pt, mem_pt, eval_phi]

/-- `phi P` is of finite presentation, so Mathlib's Chevalley theorem applies to it. -/
lemma phi_finitePresentation {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ) :
    (phi P).FinitePresentation := by
  have h1 : (phi P).comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ)) =
      algebraMap ℂ (MvPolynomial (Fin n) ℂ) :=
    (aeval P : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).comp_algebraMap
  have h2 : ((phi P).comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).FiniteType := by
    rw [h1, RingHom.finiteType_algebraMap]
    infer_instance
  exact RingHom.FinitePresentation.of_finiteType.mp (RingHom.FiniteType.of_comp_finiteType h2)

/-- The preimage under `pt` of the spectral zero locus of a set `s` is the zero locus in `ℂ^n`
of the ideal spanned by `s`. -/
lemma preimage_pt_zeroLocus {n : ℕ} (s : Set (MvPolynomial (Fin n) ℂ)) :
    pt ⁻¹' (PrimeSpectrum.zeroLocus s) = MvPolynomial.zeroLocus ℂ (Ideal.span s) := by
  ext x
  rw [MvPolynomial.zeroLocus_span, Set.mem_preimage, PrimeSpectrum.mem_zeroLocus]
  simp [Set.subset_def, mem_pt]

/-- Input side: every constructible subset of `ℂ^n` is the preimage under `pt` of a
constructible subset of the prime spectrum. -/
lemma exists_spec_of_isZariskiConstructible {n : ℕ} {S : Set (Fin n → ℂ)}
    (hS : IsZariskiConstructible S) :
    ∃ T : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ)), IsConstructible T ∧ S = pt ⁻¹' T := by
  refine BooleanSubalgebra.closure_bot_sup_induction
    (p := fun S _ => ∃ T : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ)),
      IsConstructible T ∧ S = pt ⁻¹' T) ?_ ?_ ?_ ?_ hS
  · rintro _ ⟨I, rfl⟩
    refine ⟨PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin n) ℂ)), ?_, ?_⟩
    · rw [← isConstructible_compl]
      exact (isRetrocompact_zeroLocus_compl_of_fg (IsNoetherian.noetherian I)).isConstructible
        (isClosed_zeroLocus _).isOpen_compl
    · rw [preimage_pt_zeroLocus, Ideal.span_eq]
  · exact ⟨∅, IsConstructible.empty, rfl⟩
  · rintro _ _ _ _ ⟨T₁, hT₁, rfl⟩ ⟨T₂, hT₂, rfl⟩
    exact ⟨T₁ ∪ T₂, hT₁.union hT₂, rfl⟩
  · rintro _ _ ⟨T, hT, rfl⟩
    exact ⟨Tᶜ, hT.compl, rfl⟩

/-- Output side: the preimage under `pt` of a constructible subset of the prime spectrum is a
constructible subset of `ℂ^m`. -/
lemma isZariskiConstructible_preimage {m : ℕ} {T : Set (PrimeSpectrum (MvPolynomial (Fin m) ℂ))}
    (hT : IsConstructible T) : IsZariskiConstructible (pt ⁻¹' T) := by
  obtain ⟨D, rfl⟩ := exists_constructibleSetData_iff.mpr hT
  rw [ConstructibleSetData.toSet, Set.preimage_iUnion₂]
  refine BooleanSubalgebra.biSup_mem D.finite_toSet fun d _ => ?_
  rw [BasicConstructibleSetData.toSet, Set.preimage_sdiff, preimage_pt_zeroLocus,
    preimage_pt_zeroLocus]
  exact BooleanSubalgebra.sdiff_mem (BooleanSubalgebra.subset_closure ⟨_, rfl⟩)
    (BooleanSubalgebra.subset_closure ⟨_, rfl⟩)

/-- The fibre step, by the Nullstellensatz: a prime of a locally closed piece
`V(s) \ V(f)` of the spectrum lying over the point `pt y` can be replaced by a point `pt x` of
the same piece with `P x = y`. -/
lemma fibre {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ) (s : Set (MvPolynomial (Fin n) ℂ))
    (f : MvPolynomial (Fin n) ℂ) (y : Fin m → ℂ) (p : PrimeSpectrum (MvPolynomial (Fin n) ℂ))
    (hp : p ∈ PrimeSpectrum.zeroLocus s \ PrimeSpectrum.zeroLocus {f})
    (hpy : comap (phi P) p = pt y) :
    ∃ x : Fin n → ℂ, pt x ∈ PrimeSpectrum.zeroLocus s \ PrimeSpectrum.zeroLocus {f} ∧
      (fun j => eval x (P j)) = y := by
  rw [Set.mem_sdiff, mem_zeroLocus, mem_zeroLocus, Set.singleton_subset_iff] at hp
  obtain ⟨hs, hf⟩ := hp
  set I : Ideal (MvPolynomial (Fin n) ℂ) :=
    Ideal.span (s ∪ Set.range (fun j => P j - C (y j))) with hIdef
  have hIp : I ≤ p.asIdeal := by
    rw [hIdef, Ideal.span_le]
    rintro q (hq | ⟨j, rfl⟩)
    · exact hs hq
    · have hmem : (X j - C (y j) : MvPolynomial (Fin m) ℂ) ∈ (comap (phi P) p).asIdeal := by
        rw [hpy, mem_pt]
        simp
      rw [comap_asIdeal, Ideal.mem_comap] at hmem
      simpa [phi, MvPolynomial.algebraMap_eq] using hmem
  have hrad : f ∉ I.radical := fun h => hf ((p.isPrime.radical_le_iff.mpr hIp) h)
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff] at hrad
  push Not at hrad
  obtain ⟨x, hxI, hxf⟩ := hrad
  rw [hIdef, MvPolynomial.zeroLocus_span] at hxI
  refine ⟨x, ?_, ?_⟩
  · rw [Set.mem_sdiff, mem_zeroLocus, mem_zeroLocus, Set.singleton_subset_iff]
    refine ⟨fun q hq => ?_, fun h => hxf ?_⟩
    · rw [SetLike.mem_coe, mem_pt]
      simpa using hxI q (Or.inl hq)
    · rw [SetLike.mem_coe, mem_pt] at h
      simpa using h
  · funext j
    have := hxI (P j - C (y j)) (Or.inr ⟨j, rfl⟩)
    simp only [map_sub, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at this
    simpa [sub_eq_zero] using this

/-- The image of a constructible set is the preimage under `pt` of the image in the spectrum. -/
lemma image_eq_preimage {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ)
    (T : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))) (hT : IsConstructible T) :
    (fun x j => eval x (P j)) '' (pt ⁻¹' T) = pt ⁻¹' (comap (phi P) '' T) := by
  obtain ⟨D, hD⟩ := exists_constructibleSetData_iff.mpr hT
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨pt x, hx, comap_pt P x⟩
  · rintro ⟨p, hp, hpy⟩
    rw [← hD, ConstructibleSetData.toSet, Set.mem_iUnion₂] at hp
    obtain ⟨d, hd, hpd⟩ := hp
    obtain ⟨x, hx, hxy⟩ := fibre P _ _ y p hpd hpy
    refine ⟨x, ?_, hxy⟩
    rw [Set.mem_preimage, ← hD, ConstructibleSetData.toSet, Set.mem_iUnion₂]
    exact ⟨d, hd, hx⟩

end OMA.P_mo_232072

open OMA.P_mo_232072 in
theorem OMA.solution : type_of% @OMA.S_mo_232072.main := by
  intro n m P S hS
  obtain ⟨T, hT, rfl⟩ := exists_spec_of_isZariskiConstructible hS
  rw [image_eq_preimage P T hT]
  exact isZariskiConstructible_preimage
    (PrimeSpectrum.isConstructible_comap_image (phi_finitePresentation P) hT)
