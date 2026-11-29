import OMAStatements.S_mo_242502

section

private lemma degree_eq_zero_iff_eq_zero {σ : Type*} (x : σ →₀ ℕ) :
    x.sum (fun _ e => e) = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    by_contra hi
    have hmem : i ∈ x.support := Finsupp.mem_support_iff.mpr hi
    have hle : x i ≤ x.sum (fun _ e => e) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    exact hi (Nat.eq_zero_of_le_zero (hle.trans_eq h))
  · rintro rfl
    simp

private lemma coeff_zero_eq_zero_iff_mem_idealOfVars {k : Type*} [Field k] (n : ℕ)
    (p : MvPolynomial (Fin n) k) :
    p.coeff 0 = 0 ↔ p ∈ MvPolynomial.idealOfVars (Fin n) k := by
  have hpow : MvPolynomial.idealOfVars (Fin n) k ^ 1 = MvPolynomial.idealOfVars (Fin n) k :=
    pow_one _
  rw [← hpow, MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro hp x hx
    have hx0 : x.sum (fun _ e => e) = 0 := Nat.lt_one_iff.mp hx
    rw [(degree_eq_zero_iff_eq_zero x).mp hx0]
    exact hp
  · intro h
    refine h 0 ?_
    simp [Finsupp.degree]

private lemma idealOfVars_isMaximal {k : Type*} [Field k] (n : ℕ) :
    (MvPolynomial.idealOfVars (Fin n) k).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · intro h1
    have hc : MvPolynomial.C (1 : k) ∈ MvPolynomial.idealOfVars (Fin n) k ^ 1 := by
      simpa using h1
    rw [MvPolynomial.C_mem_pow_idealOfVars_iff] at hc
    simp at hc
  · intro J p hmJ hpm hpJ
    have hpc : p.coeff 0 ≠ 0 := by
      rwa [Ne, coeff_zero_eq_zero_iff_mem_idealOfVars]
    have hsub : p - MvPolynomial.C (p.coeff 0) ∈ MvPolynomial.idealOfVars (Fin n) k := by
      rw [← coeff_zero_eq_zero_iff_mem_idealOfVars]
      simp [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
    have hsubJ : p - MvPolynomial.C (p.coeff 0) ∈ J := hmJ hsub
    have hCJ : MvPolynomial.C (p.coeff 0) ∈ J := by
      simpa using J.sub_mem hpJ hsubJ
    have h1 : (1 : MvPolynomial (Fin n) k) =
        MvPolynomial.C (p.coeff 0)⁻¹ * MvPolynomial.C (p.coeff 0) := by
      rw [← map_mul, inv_mul_cancel₀ hpc, map_one]
    rw [h1]
    exact J.mul_mem_left _ hCJ

private lemma homogeneous_le_idealOfVars {k : Type*} [Field k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k))
    (hI : ∀ p ∈ I, ∀ d : ℕ, MvPolynomial.homogeneousComponent d p ∈ I)
    (hItop : I ≠ ⊤) :
    I ≤ MvPolynomial.idealOfVars (Fin n) k := by
  intro p hp
  rw [← coeff_zero_eq_zero_iff_mem_idealOfVars]
  by_contra hpc
  have h0 : MvPolynomial.homogeneousComponent 0 p ∈ I := hI p hp 0
  rw [MvPolynomial.homogeneousComponent_zero] at h0
  have h1 : (1 : MvPolynomial (Fin n) k) ∈ I := by
    have heq : (1 : MvPolynomial (Fin n) k) =
        MvPolynomial.C (p.coeff 0)⁻¹ * MvPolynomial.C (p.coeff 0) := by
      rw [← map_mul, inv_mul_cancel₀ hpc, map_one]
    rw [heq]
    exact I.mul_mem_left _ h0
  exact hItop (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)

private lemma isSMulRegular_quotient_mk_iff {R : Type*} [CommRing R] (I : Ideal R) (r : R) :
    IsSMulRegular (R ⧸ I) (Ideal.Quotient.mk I r) ↔ IsSMulRegular (R ⧸ I) r := by
  simp only [IsSMulRegular, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply,
    Ideal.Quotient.algebraMap_eq]

private lemma top_ne_bot_of_nontrivial {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (h : Nontrivial M) : (⊤ : Submodule R M) ≠ ⊥ := by
  intro hbot
  obtain ⟨a, b, hab⟩ := h
  rw [Submodule.eq_bot_iff] at hbot
  exact hab ((hbot a Submodule.mem_top).trans (hbot b Submodule.mem_top).symm)

end

open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_242502.main := by
  intro k _ n I hI
  dsimp only
  set R := MvPolynomial (Fin n) k
  set m := MvPolynomial.idealOfVars (Fin n) k
  set Q := R ⧸ I
  have hmMax : m.IsMaximal := idealOfVars_isMaximal n
  constructor
  · rintro ⟨h0, hup⟩
    obtain ⟨xs, hlen, _, hreg0⟩ := h0
    have hntQ : Nontrivial Q := hreg0.nontrivial
    have hItop : I ≠ ⊤ := by
      intro htop
      have : Subsingleton Q := Ideal.Quotient.subsingleton_iff.mpr htop
      exact false_of_nontrivial_of_subsingleton Q
    have hIm : I ≤ m := homogeneous_le_idealOfVars n I hI hItop
    have hdisj : ∀ r ∈ m, ¬ IsSMulRegular Q r := by
      intro r hrm hregR
      have hregX : IsSMulRegular Q (Ideal.Quotient.mk I r) :=
        (isSMulRegular_quotient_mk_iff I r).mpr hregR
      have hntQuot : Nontrivial (QuotSMulTop (Ideal.Quotient.mk I r) Q) := by
        rw [Submodule.Quotient.nontrivial_iff]
        intro htop
        have h1 : (1 : Q) ∈ Ideal.Quotient.mk I r • (⊤ : Submodule Q Q) := by
          rw [htop]
          trivial
        rw [Submodule.mem_smul_pointwise_iff_exists] at h1
        obtain ⟨q, _, hq⟩ := h1
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [smul_eq_mul, ← map_mul, Ideal.Quotient.mk_eq_one_iff_sub_mem] at hq
        have h1m : (1 : R) ∈ m := by
          have : (1 : R) = r * s - (r * s - 1) := by ring
          rw [this]
          exact m.sub_mem (m.mul_mem_right s hrm) (hIm hq)
        exact hmMax.ne_top (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
      have hregList : RingTheory.Sequence.IsRegular Q [Ideal.Quotient.mk I r] := by
        rw [RingTheory.Sequence.isRegular_cons_iff]
        refine ⟨hregX, ?_⟩
        rw [RingTheory.Sequence.isRegular_iff, Ideal.ofList_nil, Submodule.bot_smul]
        exact ⟨RingTheory.Sequence.IsWeaklyRegular.nil _ _, top_ne_bot_of_nontrivial hntQuot⟩
      have h1mem : 1 ∈ {d : ℕ | ∃ xs : List Q, xs.length = d ∧
          (∀ x ∈ xs, x ∈ m.map (Ideal.Quotient.mk I)) ∧ RingTheory.Sequence.IsRegular Q xs} := by
        refine ⟨[Ideal.Quotient.mk I r], rfl, ?_, hregList⟩
        intro x hx
        simp only [List.mem_singleton] at hx
        rw [hx]
        exact Ideal.mem_map_of_mem _ hrm
      have hle := hup h1mem
      omega
    obtain ⟨Ia, hIa⟩ := associatedPrimes.nonempty R Q
    obtain ⟨p, hp, hmp⟩ :=
      (m.subset_union_prime_finite (associatedPrimes.finite R Q) Ia Ia
        (fun _ hin _ _ => IsAssociatedPrime.isPrime hin)).mp (by
        rw [biUnion_associatedPrimes_eq_compl_regular R Q]
        exact fun r hr => hdisj r hr)
    have hpeq : m = p := hmMax.eq_of_le (IsAssociatedPrime.isPrime hp).ne_top hmp
    rwa [hpeq]
  · intro hm
    have hntQ : Nontrivial Q := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hempty := associatedPrimes.eq_empty_of_subsingleton (R := R) (M := Q)
      rw [hempty] at hm
      exact hm
    refine ⟨?_, ?_⟩
    · refine ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
      rw [RingTheory.Sequence.isRegular_iff, Ideal.ofList_nil, Submodule.bot_smul]
      exact ⟨RingTheory.Sequence.IsWeaklyRegular.nil _ _, top_ne_bot_of_nontrivial hntQ⟩
    · rintro d ⟨xs, rfl, hxs, hreg⟩
      cases xs with
      | nil => exact le_refl 0
      | cons x xs' =>
        exfalso
        rw [RingTheory.Sequence.isRegular_cons_iff] at hreg
        have hxm : x ∈ m.map (Ideal.Quotient.mk I) := hxs x List.mem_cons_self
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hxm
        obtain ⟨r, hrm, rfl⟩ := hxm
        have hregR : IsSMulRegular Q r := (isSMulRegular_quotient_mk_iff I r).mp hreg.1
        have hmemUnion : r ∈ ⋃ p ∈ associatedPrimes R Q, (p : Set R) :=
          Set.mem_iUnion₂_of_mem hm hrm
        rw [biUnion_associatedPrimes_eq_compl_regular R Q] at hmemUnion
        exact hmemUnion hregR
