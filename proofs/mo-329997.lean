import OMAStatements.S_mo_329997

open OMA.S_mo_329997
open AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_329997.main := by
  intro R _ _ _ hR
  obtain ⟨a, ha, hau⟩ := Ring.exists_not_isUnit_of_not_isField hR
  obtain ⟨p, hp⟩ :=
    (UniqueFactorizationMonoid.exists_prime_iff (α := R)).2 ⟨a, ha, hau⟩
  refine ⟨PrimeSpectrum.basicOpen p, IsAffineOpen.Spec_basicOpen (R := R) p, ?_, ?_⟩
  · change (↑(PrimeSpectrum.basicOpen p) : Set (PrimeSpectrum R)).Nonempty
    let q : PrimeSpectrum R := ⟨⊥, inferInstance⟩
    refine ⟨q, (PrimeSpectrum.mem_basicOpen p q).2 ?_⟩
    change p ∉ (⊥ : Ideal R)
    simpa only [Ideal.mem_bot] using hp.ne_zero
  · change IsIrreducible ((↑(PrimeSpectrum.basicOpen p) : Set (PrimeSpectrum R))ᶜ)
    let q : PrimeSpectrum R :=
      ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).2 hp⟩
    have hq : closure ({q} : Set (PrimeSpectrum R)) = PrimeSpectrum.zeroLocus {p} := by
      rw [PrimeSpectrum.closure_singleton]
      change PrimeSpectrum.zeroLocus (↑(Ideal.span {p}) : Set R) = _
      exact PrimeSpectrum.zeroLocus_span {p}
    rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl, ← hq]
    exact isIrreducible_singleton.closure
