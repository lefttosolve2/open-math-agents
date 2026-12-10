import OMAStatements.S_mo_361417

open OMA.S_mo_361417

abbrev MoA := Polynomial ℂ
abbrev MoM := MoA ⧸ Ideal.span {(Polynomial.X : MoA)}
abbrev MoR := TrivSqZeroExt MoA MoM

lemma mo361417_X_smul (m : MoM) : (Polynomial.X : MoA) • m = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective m
  show Ideal.Quotient.mk _ (Polynomial.X * q) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

lemma mo361417_smul_eq_zero (p : MoA) :
    p • (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : MoA)}) 1 : MoM) = 0 ↔ p.eval 0 = 0 := by
  show Ideal.Quotient.mk _ (p * 1) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, mul_one, Polynomial.X_dvd_iff,
    Polynomial.coeff_zero_eq_eval_zero]

lemma mo361417_nil_eq :
    nilradical MoR = RingHom.ker (TrivSqZeroExt.fstHom ℂ MoA MoM) := by
  ext x
  rw [mem_nilradical, RingHom.mem_ker]
  constructor
  · rintro ⟨n, hn⟩
    have : (TrivSqZeroExt.fst x) ^ n = 0 := by
      rw [← TrivSqZeroExt.fst_pow, hn]; rfl
    exact pow_eq_zero_iff'.1 this |>.1
  · intro h
    refine ⟨2, ?_⟩
    have hx : x = TrivSqZeroExt.inr (TrivSqZeroExt.snd x) := by
      have := TrivSqZeroExt.inl_fst_add_inr_snd_eq x
      have h0 : TrivSqZeroExt.fst x = 0 := h
      rw [h0] at this
      simpa using this.symm
    rw [pow_two]
    conv_lhs => rw [hx]
    exact TrivSqZeroExt.inr_mul_inr _ _ _

lemma mo361417_mem_nil (x : MoR) : x ∈ nilradical MoR ↔ TrivSqZeroExt.fst x = 0 := by
  rw [mo361417_nil_eq]; rfl

lemma mo361417_fst_surj : Function.Surjective (TrivSqZeroExt.fstHom ℂ MoA MoM) := by
  intro p
  exact ⟨TrivSqZeroExt.inl p, TrivSqZeroExt.fst_inl MoM p⟩

lemma mo361417_ft : Algebra.FiniteType ℂ MoR := by
  classical
  refine ⟨⟨({TrivSqZeroExt.inl (Polynomial.X : MoA),
      TrivSqZeroExt.inr (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : MoA)}) 1)} :
      Finset MoR), ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  have hinl : ∀ p : MoA, (TrivSqZeroExt.inl p : MoR) ∈ Algebra.adjoin ℂ
      (↑({TrivSqZeroExt.inl (Polynomial.X : MoA),
        TrivSqZeroExt.inr (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : MoA)}) 1)} :
        Finset MoR) : Set MoR) := by
    intro p
    have h1 := Polynomial.aeval_algHom_apply (TrivSqZeroExt.inlAlgHom ℂ MoA MoM)
        (Polynomial.X : MoA) p
    rw [Polynomial.aeval_X_left_apply] at h1
    have h2 : (TrivSqZeroExt.inl p : MoR) =
        Polynomial.aeval (TrivSqZeroExt.inl (Polynomial.X : MoA) : MoR) p := h1.symm
    rw [h2]
    exact (Algebra.adjoin_mono (by simp)) (Polynomial.aeval_mem_adjoin_singleton ℂ _)
  obtain ⟨q, hq⟩ : ∃ q : MoA, TrivSqZeroExt.snd x =
      q • (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : MoA)}) 1 : MoM) := by
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (TrivSqZeroExt.snd x)
    refine ⟨q, ?_⟩
    rw [← hq]
    show _ = Ideal.Quotient.mk _ (q * 1)
    rw [mul_one]
  have hx : x = TrivSqZeroExt.inl (TrivSqZeroExt.fst x) + TrivSqZeroExt.inl q *
      TrivSqZeroExt.inr (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : MoA)}) 1) := by
    rw [TrivSqZeroExt.inl_mul_inr, ← hq]
    exact (TrivSqZeroExt.inl_fst_add_inr_snd_eq x).symm
  rw [hx]
  exact add_mem (hinl _) (mul_mem (hinl q) (Algebra.subset_adjoin (by simp)))

noncomputable def mo361417_e : (MoR ⧸ nilradical MoR) ≃ₐ[ℂ] MoA :=
  (Ideal.quotientEquivAlgOfEq ℂ mo361417_nil_eq).trans
    (Ideal.quotientKerAlgEquivOfSurjective mo361417_fst_surj)

lemma mo361417_e_mk (r : MoR) :
    mo361417_e (Ideal.Quotient.mk (nilradical MoR) r) = TrivSqZeroExt.fst r := by
  simp [mo361417_e]

lemma mo361417_prime : (nilradical MoR).IsPrime := by
  rw [mo361417_nil_eq]
  exact RingHom.ker_isPrime _

lemma mo361417_reduced [hp : (nilradical MoR).IsPrime] :
    IsReduced (Localization.AtPrime (nilradical MoR)) := by
  constructor
  rintro x ⟨n, hn⟩
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nilradical MoR).primeCompl x
  have hr : algebraMap MoR (Localization.AtPrime (nilradical MoR)) (r ^ n) = 0 := by
    have : algebraMap MoR (Localization.AtPrime (nilradical MoR)) r =
        IsLocalization.mk' (Localization.AtPrime (nilradical MoR)) r s *
          algebraMap MoR (Localization.AtPrime (nilradical MoR)) s :=
      (IsLocalization.mk'_spec _ r s).symm
    rw [map_pow, this, mul_pow, hn, zero_mul]
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (nilradical MoR).primeCompl _ _).1 hr
  have hm' : (m : MoR) ∉ nilradical MoR := m.2
  have hm2 : TrivSqZeroExt.fst (m : MoR) ≠ 0 := fun h => hm' ((mo361417_mem_nil _).2 h)
  have hfst : TrivSqZeroExt.fst (r : MoR) = 0 := by
    have h1 := congrArg TrivSqZeroExt.fst hm
    rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow] at h1
    exact pow_eq_zero_iff'.1 ((mul_eq_zero.1 h1).resolve_left hm2) |>.1
  rw [IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨TrivSqZeroExt.inl (Polynomial.X : MoA), ?_⟩, ?_⟩
  · show _ ∉ nilradical MoR
    rw [mo361417_mem_nil]
    show (Polynomial.X : MoA) ≠ 0
    exact Polynomial.X_ne_zero
  · have hr' : r = TrivSqZeroExt.inr (TrivSqZeroExt.snd r) := by
      have := TrivSqZeroExt.inl_fst_add_inr_snd_eq r
      rw [hfst] at this
      simpa using this.symm
    show TrivSqZeroExt.inl (Polynomial.X : MoA) * r = 0
    rw [hr', TrivSqZeroExt.inl_mul_inr, mo361417_X_smul]
    rfl

noncomputable def mo361417_eval : MoR →+* ℂ :=
  (Polynomial.evalRingHom (0 : ℂ)).comp (TrivSqZeroExt.fstHom ℂ MoA MoM).toRingHom

lemma mo361417_assoc : (RingHom.ker mo361417_eval) ∈ associatedPrimes MoR MoR := by
  have hprime : (RingHom.ker mo361417_eval).IsPrime := RingHom.ker_isPrime _
  refine ⟨hprime, TrivSqZeroExt.inr (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : MoA)}) 1), ?_⟩
  rw [← hprime.radical]
  congr 1
  ext r
  rw [Submodule.mem_colon_singleton, RingHom.mem_ker]
  have hr : r = TrivSqZeroExt.inl (TrivSqZeroExt.fst r) + TrivSqZeroExt.inr (TrivSqZeroExt.snd r) :=
    (TrivSqZeroExt.inl_fst_add_inr_snd_eq r).symm
  have h1 : r • (TrivSqZeroExt.inr (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : MoA)}) 1) : MoR)
      = TrivSqZeroExt.inr (TrivSqZeroExt.fst r •
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : MoA)}) 1 : MoM)) := by
    rw [smul_eq_mul]
    conv_lhs => rw [hr]
    rw [add_mul, TrivSqZeroExt.inr_mul_inr, add_zero, TrivSqZeroExt.inl_mul_inr]
  rw [h1]
  show Polynomial.eval 0 (TrivSqZeroExt.fst r) = 0 ↔ _
  rw [Submodule.mem_bot]
  constructor
  · intro h
    rw [(mo361417_smul_eq_zero _).2 h]
    exact TrivSqZeroExt.inr_zero _
  · intro h
    have := congrArg TrivSqZeroExt.snd h
    exact (mo361417_smul_eq_zero _).1 (by simpa using this)

lemma mo361417_embedded : ∃ p ∈ associatedPrimes MoR MoR, p ≠ nilradical MoR := by
  refine ⟨_, mo361417_assoc, fun h => ?_⟩
  have : (TrivSqZeroExt.inl (Polynomial.X : MoA) : MoR) ∈ RingHom.ker mo361417_eval := by
    rw [RingHom.mem_ker]
    show Polynomial.eval 0 (TrivSqZeroExt.fst (TrivSqZeroExt.inl (Polynomial.X : MoA) : MoR)) = 0
    simp
  rw [h, mo361417_mem_nil] at this
  exact Polynomial.X_ne_zero this

noncomputable def mo361417_s : (MoR ⧸ nilradical MoR) →ₐ[ℂ] MoR :=
  (TrivSqZeroExt.inlAlgHom ℂ MoA MoM).comp mo361417_e.toAlgHom

lemma mo361417_s_apply (a : MoR ⧸ nilradical MoR) :
    mo361417_s a = TrivSqZeroExt.inl (mo361417_e a) := rfl

lemma mo361417_section (a : MoR ⧸ nilradical MoR) :
    Ideal.Quotient.mk (nilradical MoR) (mo361417_s a) = a := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [mo361417_s_apply, mo361417_e_mk, Ideal.Quotient.eq, mo361417_mem_nil]
  simp

lemma mo361417_compl_gen {R : Type} [CommRing R] [Algebra ℂ R] (s : (R ⧸ nilradical R) →ₐ[ℂ] R)
    (hs : ∀ a, Ideal.Quotient.mk (nilradical R) (s a) = a) :
    IsCompl (LinearMap.range s.toLinearMap) ((nilradical R).restrictScalars ℂ) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro x ⟨a, rfl⟩ hx
    have h0 : a = 0 := by
      rw [← hs a]
      exact (Ideal.Quotient.eq_zero_iff_mem).2 hx
    subst h0
    exact map_zero _
  · rw [codisjoint_iff, eq_top_iff]
    intro r _
    rw [Submodule.mem_sup]
    refine ⟨s (Ideal.Quotient.mk (nilradical R) r), ⟨_, rfl⟩, r - s (Ideal.Quotient.mk _ r), ?_, ?_⟩
    · show _ ∈ nilradical R
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hs, sub_self]
    · simp

lemma mo361417_sq : nilradical MoR ^ 2 = ⊥ := by
  rw [pow_two, ← le_bot_iff, Ideal.mul_le]
  intro r hr t ht
  have hr' : r = TrivSqZeroExt.inr (TrivSqZeroExt.snd r) := by
    have := TrivSqZeroExt.inl_fst_add_inr_snd_eq r
    rw [(mo361417_mem_nil r).1 hr] at this
    simpa using this.symm
  have ht' : t = TrivSqZeroExt.inr (TrivSqZeroExt.snd t) := by
    have := TrivSqZeroExt.inl_fst_add_inr_snd_eq t
    rw [(mo361417_mem_nil t).1 ht] at this
    simpa using this.symm
  rw [hr', ht', TrivSqZeroExt.inr_mul_inr]
  exact Submodule.zero_mem _

theorem OMA.solution : type_of% @OMA.S_mo_361417.main := by
  exact ⟨MoR, inferInstance, inferInstance, mo361417_ft, mo361417_prime,
    @mo361417_reduced mo361417_prime, mo361417_embedded, ⟨mo361417_e⟩, mo361417_s,
    mo361417_section, mo361417_compl_gen _ mo361417_section, mo361417_sq⟩
