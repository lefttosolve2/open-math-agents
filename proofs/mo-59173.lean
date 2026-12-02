import OMAStatements.S_mo_59173
import Mathlib
open AlgebraicGeometry CategoryTheory OMA.S_mo_59173
theorem OMA.solution : type_of% @OMA.S_mo_59173.main := by
  constructor
  · unfold f
    let a := CommRingCat.ofHom (algebraMap ℤ ℚ)
    haveI : Epi a := ⟨fun g h _ => CommRingCat.hom_ext (Subsingleton.elim _ _)⟩
    change UniversallyInjective (Spec.map a)
    haveI : Mono (Spec.map a) := by change Mono (Scheme.Spec.map a.op); infer_instance
    infer_instance
  · rintro ⟨Z,g,i,hg,hi,e⟩
    have h := i.isLocallyClosed_range
    have hs : Function.Surjective g := ((topologically @IsHomeomorph).universally_le _ hg : IsHomeomorph g).surjective
    have he : Set.range (⇑f) = Set.range (⇑i) := by
      rw [← e]
      change Set.range (fun x => i (g x)) = _
      ext x; constructor
      · rintro ⟨y,rfl⟩; exact ⟨_,rfl⟩
      · rintro ⟨z,rfl⟩; obtain ⟨y,rfl⟩ := hs z; exact ⟨_,rfl⟩
    rw [← he] at h
    change IsLocallyClosed (Set.range (PrimeSpectrum.comap (algebraMap ℤ ℚ))) at h
    have hr : Set.range (PrimeSpectrum.comap (algebraMap ℤ ℚ)) = {⟨⊥, Ideal.isPrime_bot⟩} := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y,rfl⟩
        apply PrimeSpectrum.ext
        have hy : y.asIdeal = ⊥ := Ideal.eq_bot_of_prime y.asIdeal
        change Ideal.comap _ y.asIdeal = ⊥
        rw [hy]; ext x; change ((x : ℚ) = 0) ↔ x = 0; simp
      · rintro rfl
        exact ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext (by ext x; change ((x : ℚ) = 0) ↔ x = 0; simp)⟩
    rw [hr] at h
    have hd : Dense ({⟨⊥, Ideal.isPrime_bot⟩} : Set (PrimeSpectrum ℤ)) := by rw [dense_iff_closure_eq, PrimeSpectrum.closure_singleton]; simp
    rcases h with ⟨U,C,hU,hC,heq⟩
    have hc : C = Set.univ := by
      apply Set.univ_subset_iff.mp
      rw [← hd.closure_eq]
      apply closure_minimal _ hC
      rw [heq]; exact Set.inter_subset_right
    rw [hc, Set.inter_univ] at heq
    rw [← heq] at hU
    obtain ⟨_, ⟨r,rfl⟩, hm, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (Set.mem_singleton _) hU
    have hn : r ≠ 0 := hm
    obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (r.natAbs+1)
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    let q : PrimeSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr hpz⟩
    have hq : q ∈ PrimeSpectrum.basicOpen r := by
      change r ∉ Ideal.span {(p : ℤ)}
      rw [Ideal.mem_span_singleton]
      intro hdv
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hdv)
      simp at hle; omega
    have eqb := congrArg PrimeSpectrum.asIdeal (Set.mem_singleton_iff.mp (hsub hq))
    change Ideal.span {(p : ℤ)} = ⊥ at eqb
    simpa [Ideal.span_singleton_eq_bot, hp.ne_zero] using eqb
