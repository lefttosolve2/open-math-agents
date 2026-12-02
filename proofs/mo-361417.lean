import OMAStatements.S_mo_361417

namespace OMA.X_mo_361417
open Polynomial

abbrev B := ℂ[X] × DualNumber ℂ

noncomputable def phi1 : B →ₐ[ℂ] ℂ := (Polynomial.aeval (0:ℂ)).comp (AlgHom.fst ℂ _ _)
noncomputable def phi2 : B →ₐ[ℂ] ℂ := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp (AlgHom.snd ℂ _ _)

noncomputable def Asub : Subalgebra ℂ B := AlgHom.equalizer phi1 phi2

abbrev A := ↥Asub

lemma mem_A (x : B) : x ∈ Asub ↔ x.1.eval 0 = x.2.fst := by
  simp [Asub, AlgHom.mem_equalizer, phi1, phi2,  
  ]

noncomputable def e : A := ⟨(0, TrivSqZeroExt.inr 1), by rw [mem_A]; simp⟩

noncomputable def secB : ℂ[X] →ₐ[ℂ] B :=
  (AlgHom.id ℂ ℂ[X]).prod ((TrivSqZeroExt.inlAlgHom ℂ ℂ ℂ).comp (Polynomial.aeval (0:ℂ)))

noncomputable def sec : ℂ[X] →ₐ[ℂ] A :=
  secB.codRestrict Asub (fun p => by rw [mem_A]; simp [secB])

noncomputable def proj : A →ₐ[ℂ] ℂ[X] := (AlgHom.fst ℂ _ _).comp Asub.val

lemma proj_sec (p : ℂ[X]) : proj (sec p) = p := rfl

lemma decomp (x : A) : x = sec (proj x) + (x.1.2.snd) • e := by
  obtain ⟨⟨p, a⟩, h⟩ := x
  rw [mem_A] at h
  apply Subtype.ext
  ext
  · simp [sec, secB, proj, e]
  · simp [sec, secB, proj, e, h]
  · simp [sec, secB, proj, e]

lemma e_mul_e : e * e = 0 := by
  apply Subtype.ext
  ext <;> simp [e]

lemma sec_mul_e (p : ℂ[X]) : sec p * e = (p.eval 0) • e := by
  apply Subtype.ext
  ext <;> simp [e, sec, secB]


lemma e_ne : e ≠ 0 := by
  intro h
  have := congrArg (fun x : A => x.1.2.snd) h
  simp [e] at this

lemma smul_e_sq (c : ℂ) : (c • e) * (c • e) = 0 := by
  rw [smul_mul_smul_comm, e_mul_e, smul_zero]

lemma mem_nil (x : A) : x ∈ nilradical A ↔ proj x = 0 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (mem_nilradical).1 h
    have : (proj x) ^ n = 0 := by rw [← map_pow, hn, map_zero]
    exact eq_zero_of_pow_eq_zero this
  · intro h
    rw [mem_nilradical]
    refine ⟨2, ?_⟩
    rw [decomp x, h, map_zero, zero_add, pow_two, smul_e_sq]


lemma nil_eq : nilradical A = RingHom.ker proj := by
  ext x; rw [mem_nil, RingHom.mem_ker]

lemma proj_surj : Function.Surjective proj := fun p => ⟨sec p, rfl⟩

noncomputable def qe : (A ⧸ nilradical A) ≃ₐ[ℂ] ℂ[X] :=
  (Ideal.quotientEquivAlgOfEq ℂ nil_eq).trans (Ideal.quotientKerAlgEquivOfSurjective proj_surj)

lemma qe_mk (x : A) : qe (Ideal.Quotient.mk _ x) = proj x := rfl

noncomputable def s : (A ⧸ nilradical A) →ₐ[ℂ] A := sec.comp qe.toAlgHom

lemma s_sec : (Ideal.Quotient.mkₐ ℂ (nilradical A)).comp s = AlgHom.id ℂ _ := by
  apply AlgHom.ext
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [Ideal.Quotient.eq, mem_nil]
  simp [s, qe_mk, proj_sec]

noncomputable def mI : Ideal A := RingHom.ker ((Polynomial.aeval (0:ℂ)).comp proj)

lemma mem_mI (x : A) : x ∈ mI ↔ (proj x).eval 0 = 0 := by
  simp [mI]

lemma mI_max : mI.IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  exact ⟨sec (Polynomial.C c), by simp [proj_sec]⟩

lemma secX_mem : sec Polynomial.X ∈ mI := by rw [mem_mI, proj_sec]; simp

lemma secX_not_nil : sec Polynomial.X ∉ nilradical A := by
  rw [mem_nil, proj_sec]; exact Polynomial.X_ne_zero

lemma nil_le : nilradical A ≤ mI := by
  intro x hx
  rw [mem_nil] at hx
  rw [mem_mI, hx]; simp

lemma mI_ne : mI ≠ nilradical A := fun h => secX_not_nil (h ▸ secX_mem)

lemma nil_prime : (nilradical A).IsPrime := by
  rw [nil_eq]; exact RingHom.ker_isPrime _


lemma mul_e (x : A) : x * e = ((proj x).eval 0) • e := by
  conv_lhs => rw [decomp x]
  rw [add_mul, sec_mul_e, smul_mul_assoc, e_mul_e, smul_zero, add_zero]

lemma mI_assoc : mI ∈ associatedPrimes A A := by
  refine ⟨mI_max.isPrime, e, ?_⟩
  have h : Submodule.colon (⊥ : Submodule A A) {e} = mI := by
    ext x
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul, mul_e, mem_mI]
    constructor
    · intro h; by_contra hc; exact e_ne ((smul_eq_zero.1 h).resolve_left hc)
    · intro h; rw [h, zero_smul]
  rw [h, mI_max.isPrime.radical]

lemma dim_pos : 0 < ringKrullDim A := by
  rw [ringKrullDim, Order.krullDim_pos_iff]
  refine ⟨⟨nilradical A, nil_prime⟩, ⟨mI, mI_max.isPrime⟩, ?_⟩
  exact lt_of_le_of_ne (show nilradical A ≤ mI from nil_le) (fun h => mI_ne (congrArg PrimeSpectrum.asIdeal h).symm)


lemma f_not_nil : ¬ IsNilpotent (sec Polynomial.X) := fun h => secX_not_nil ((mem_nilradical).2 h)

lemma red_loc : IsReduced (Localization.Away (sec Polynomial.X)) := by
  refine ⟨fun y hy => ?_⟩
  obtain ⟨n, hn⟩ := hy
  obtain ⟨⟨x, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (sec Polynomial.X)) y
  rw [← IsLocalization.mk'_pow, IsLocalization.mk'_eq_zero_iff] at hn
  obtain ⟨⟨m, hm⟩, hmx⟩ := hn
  obtain ⟨k, rfl⟩ := hm
  have h1 : proj x = 0 := by
    have := congrArg proj hmx
    simp only [map_mul, map_pow, proj_sec, map_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (pow_ne_zero _ Polynomial.X_ne_zero)
    · exact eq_zero_of_pow_eq_zero h
  rw [IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨sec Polynomial.X, Submonoid.mem_powers _⟩, ?_⟩
  show sec Polynomial.X * x = 0
  rw [decomp x, h1, map_zero, zero_add, mul_smul_comm, sec_mul_e]
  simp

lemma fin_type : Algebra.FiniteType ℂ A := by
  classical
  refine ⟨⟨{sec Polynomial.X, e}, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  rw [decomp x]
  have h1 : sec Polynomial.X ∈ Algebra.adjoin ℂ (({sec Polynomial.X, e} : Finset A) : Set A) :=
    Algebra.subset_adjoin (by simp)
  have h2 : e ∈ Algebra.adjoin ℂ (({sec Polynomial.X, e} : Finset A) : Set A) :=
    Algebra.subset_adjoin (by simp)
  refine Subalgebra.add_mem _ ?_ (Subalgebra.smul_mem _ h2 _)
  have : sec (proj x) = Polynomial.aeval (sec Polynomial.X) (proj x) := by
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left_apply]
  rw [this]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.2 h1)
    (Polynomial.aeval_mem_adjoin_singleton ℂ _)

lemma smooth_q : Algebra.Smooth ℂ (A ⧸ nilradical A) := by
  have : Algebra.Smooth ℂ ℂ[X] := {}
  exact Algebra.Smooth.of_equiv qe.symm

lemma part2 (A : Type) [CommRing A] [IsNoetherianRing A] (s : (A ⧸ nilradical A) →+* A)
    (hs : (Ideal.Quotient.mk (nilradical A)).comp s = RingHom.id (A ⧸ nilradical A)) :
    ∃ I : Ideal A, IsNilpotent I ∧
      Function.Bijective (fun p : (A ⧸ nilradical A) × I => s p.1 + (p.2 : A)) ∧
      ∀ (r : A ⧸ nilradical A) (p : (A ⧸ nilradical A) × I),
        s (r * p.1) + s r * (p.2 : A) = s r * (s p.1 + (p.2 : A)) := by
  have hs' : ∀ r, Ideal.Quotient.mk (nilradical A) (s r) = r := fun r => congrArg (· r) hs
  refine ⟨nilradical A, IsNoetherianRing.isNilpotent_nilradical A, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨r, i, hi⟩ ⟨r', i', hi'⟩ h
    simp only at h
    have hr : r = r' := by
      have := congrArg (Ideal.Quotient.mk (nilradical A)) h
      simpa [map_add, hs', Ideal.Quotient.eq_zero_iff_mem.2 hi,
        Ideal.Quotient.eq_zero_iff_mem.2 hi'] using this
    subst hr
    have : i = i' := add_left_cancel h
    subst this
    rfl
  · intro a
    refine ⟨(Ideal.Quotient.mk _ a, ⟨a - s (Ideal.Quotient.mk _ a), ?_⟩), ?_⟩
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hs', sub_self]
    · simp
  · intro r p
    rw [map_mul, mul_add]

end OMA.X_mo_361417

open OMA.X_mo_361417 in
theorem OMA.solution : type_of% @OMA.S_mo_361417.main := by
  refine ⟨⟨OMA.X_mo_361417.A, inferInstance, inferInstance, fin_type, nil_prime, dim_pos,
    ⟨_, f_not_nil, red_loc⟩, ⟨mI, mI_max, mI_assoc, mI_ne⟩, smooth_q, s, s_sec⟩, ?_⟩
  intro A _ _ s hs
  exact part2 A s hs
