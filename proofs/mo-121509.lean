import OMAStatements.S_mo_121509

namespace OMA

lemma mo121509_up {R : Type} [CommRing R] (s : Set (PrimeSpectrum R))
    (hs : @IsOpen _ (OMA.S_mo_121509.flatTopology R) s) :
    ∀ p q : PrimeSpectrum R, p ∈ s → p.asIdeal ≤ q.asIdeal → q ∈ s := by
  change TopologicalSpace.GenerateOpen _ s at hs
  induction hs with
  | basic u hu =>
    obtain ⟨f, rfl⟩ := hu
    intro p q hp hle
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hp ⊢
    exact hle hp
  | univ => intros; trivial
  | inter a b _ _ iha ihb =>
    intro p q hp hle
    exact ⟨iha p q hp.1 hle, ihb p q hp.2 hle⟩
  | sUnion F _ ih =>
    intro p q hp hle
    obtain ⟨t, ht, hpt⟩ := hp
    exact ⟨t, ht, ih t ht p q hpt hle⟩

lemma mo121509_comap (q : PrimeSpectrum (Localization.AtPrime (⊥ : Ideal ℤ))) :
    PrimeSpectrum.comap (algebraMap ℤ (Localization.AtPrime (⊥ : Ideal ℤ))) q =
      ⟨⊥, Ideal.isPrime_bot⟩ := by
  ext n
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  constructor
  · intro hn
    by_contra hne
    have hmem : n ∈ (⊥ : Ideal ℤ).primeCompl := hne
    have hu := IsLocalization.map_units (Localization.AtPrime (⊥ : Ideal ℤ))
      (⟨n, hmem⟩ : (⊥ : Ideal ℤ).primeCompl)
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hn hu)
  · intro hn
    have : n = 0 := hn
    subst this
    simp

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121509.main) := by
  intro h
  have key := h ℤ {⟨⊥, Ideal.isPrime_bot⟩} (by
    intro P hP
    rw [Set.mem_singleton_iff] at hP
    subst hP
    refine ⟨Set.univ, isOpen_univ, trivial, ?_⟩
    rintro _ ⟨q, _, rfl⟩
    exact OMA.mo121509_comap q)
  have h2 : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two
  have := OMA.mo121509_up _ key ⟨⊥, Ideal.isPrime_bot⟩ ⟨Ideal.span {(2 : ℤ)}, h2⟩ rfl bot_le
  rw [Set.mem_singleton_iff, PrimeSpectrum.ext_iff] at this
  have h2mem : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.subset_span rfl
  change Ideal.span {(2 : ℤ)} = ⊥ at this
  rw [this, Ideal.mem_bot] at h2mem
  norm_num at h2mem
