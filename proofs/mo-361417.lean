import OMAStatements.S_mo_361417
import Mathlib

-- Problem: mo-361417
-- Upstream: https://mathoverflow.net/questions/361417
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux361417

open Polynomial TrivSqZeroExt

abbrev P := ℂ[X]
abbrev M := P ⧸ Ideal.span {(X : P)}
abbrev R := TrivSqZeroExt P M

theorem sq_zero (x y : R) (hx : x.fst = 0) (hy : y.fst = 0) : x * y = 0 := by
  ext <;> simp [hx, hy]

theorem mem_nil (x : R) : x ∈ nilradical R ↔ x.fst = 0 := by
  rw [mem_nilradical]
  constructor
  · rintro ⟨n, hn⟩
    have h : (x ^ n).fst = 0 := by rw [hn]; rfl
    rw [fst_pow] at h
    exact IsReduced.eq_zero _ ⟨n, h⟩
  · intro h
    exact ⟨2, by rw [pow_two]; exact sq_zero x x h h⟩

theorem X_smul (m : M) : (X : P) • m = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective m
  change Ideal.Quotient.mk (Ideal.span {(X : P)}) (X * q) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self X)

theorem inlX_mul (a : R) (ha : a.fst = 0) : (inl X : R) * a = 0 := by
  ext
  · simp [ha]
  · simp [ha, X_smul]

theorem inlX_notMem : (inl X : R) ∉ nilradical R := by
  rw [mem_nil]; simp

theorem nil_prime : (nilradical R).IsPrime := by
  rw [Ideal.isPrime_iff]
  constructor
  · intro h
    have : (1 : R) ∈ nilradical R := by rw [h]; trivial
    rw [mem_nil] at this
    simp at this
  · intro x y hxy
    rw [mem_nil] at hxy ⊢
    rw [mem_nil]
    rw [fst_mul] at hxy
    exact mul_eq_zero.1 hxy

theorem snd_eq (m : M) : ∃ c : ℂ, m = c • (Ideal.Quotient.mk _ 1 : M) := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective m
  refine ⟨q.eval 0, ?_⟩
  change Ideal.Quotient.mk (Ideal.span {(X : P)}) q =
    Ideal.Quotient.mk (Ideal.span {(X : P)}) ((q.eval 0) • (1 : P))
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [Polynomial.X_dvd_iff]
  simp [coeff_zero_eq_eval_zero]

theorem finType : Algebra.FiniteType ℂ R := by
  constructor
  rw [Subalgebra.fg_def]
  refine ⟨{(inl X : R), (inr (Ideal.Quotient.mk _ 1) : R)}, by simp, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : x = inl x.fst + inr x.snd := (inl_fst_add_inr_snd_eq x).symm
  rw [hx]
  apply add_mem
  · have h1 : (inl x.fst : R) = aeval (inl X : R) x.fst := by
      have : (inlAlgHom ℂ P M) = aeval (inl X : R) := by
        apply Polynomial.algHom_ext
        simp
      rw [← this]; rfl
    rw [h1]
    have := aeval_mem_adjoin_singleton ℂ (inl X : R) (p := x.fst)
    refine Algebra.adjoin_mono ?_ this
    simp
  · obtain ⟨c, hc⟩ := snd_eq x.snd
    rw [hc]
    have : (inr (c • (Ideal.Quotient.mk _ 1 : M)) : R) = c • (inr (Ideal.Quotient.mk _ 1) : R) := by
      rw [inr_smul]
    rw [this]
    apply Subalgebra.smul_mem
    apply Algebra.subset_adjoin
    simp

theorem reduced : ∀ _ : (nilradical R).IsPrime,
    IsReduced (Localization.AtPrime (nilradical R)) := by
  intro hp
  constructor
  intro x hx
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (nilradical R).primeCompl x
  obtain ⟨n, hn⟩ := hx
  rw [← IsLocalization.mk'_pow, IsLocalization.mk'_eq_zero_iff] at hn
  obtain ⟨t, ht⟩ := hn
  have ht' : (t : R).fst ≠ 0 := fun h => t.2 ((mem_nil _).2 h)
  have ha : a.fst = 0 := by
    have h := congrArg TrivSqZeroExt.fst ht
    rw [fst_mul, fst_pow] at h
    simp only [fst_zero] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h ht'
    · exact IsReduced.eq_zero _ ⟨n, h⟩
  rw [IsLocalization.mk'_eq_zero_iff]
  exact ⟨⟨inl X, inlX_notMem⟩, inlX_mul a ha⟩

noncomputable def pp : Ideal R := Ideal.comap (fstHom ℂ P M).toRingHom (Ideal.span {(X : P)})

theorem pp_prime : pp.IsPrime := by
  have : (Ideal.span {(X : P)}).IsPrime :=
    (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  exact Ideal.comap_isPrime _ _

theorem pp_assoc : pp ∈ associatedPrimes R R := by
  refine ⟨pp_prime, inr (Ideal.Quotient.mk _ 1), ?_⟩
  have e : ∀ p : P, p • (Ideal.Quotient.mk (Ideal.span {(X : P)}) 1) =
      Ideal.Quotient.mk (Ideal.span {(X : P)}) p := fun p => by
    change Ideal.Quotient.mk (Ideal.span {(X : P)}) (p * 1) = _
    rw [mul_one]
  have h : pp = Submodule.colon (⊥ : Submodule R R) {(inr (Ideal.Quotient.mk _ 1) : R)} := by
    ext y
    rw [Submodule.mem_colon_singleton]
    change y.fst ∈ Ideal.span {(X : P)} ↔ y * inr (Ideal.Quotient.mk _ 1) = 0
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hy
      ext
      · simp
      · simp only [snd_mul, snd_inr, fst_inr, snd_zero]
        rw [e]
        simpa using hy
    · intro hy
      have h2 := congrArg TrivSqZeroExt.snd hy
      simp only [snd_mul, snd_inr, fst_inr, snd_zero] at h2
      rw [e] at h2
      simpa using h2
  rw [← h, pp_prime.radical]

theorem pp_ne : pp ≠ nilradical R := by
  intro h
  apply inlX_notMem
  rw [← h]
  change (X : P) ∈ Ideal.span {(X : P)}
  exact Ideal.mem_span_singleton_self X

theorem nil_eq_ker : nilradical R = RingHom.ker (fstHom ℂ P M) := by
  ext x
  rw [mem_nil, RingHom.mem_ker]
  rfl

noncomputable def lft : (R ⧸ nilradical R) →ₐ[ℂ] P :=
  Ideal.Quotient.liftₐ (nilradical R) (fstHom ℂ P M) (fun a ha => (mem_nil a).1 ha)

noncomputable def sec : (R ⧸ nilradical R) →ₐ[ℂ] R := (inlAlgHom ℂ P M).comp lft

theorem sec_mk (r : R) : sec (Ideal.Quotient.mk _ r) = inl r.fst := by
  simp [sec, lft]
  rfl

end OMA.Aux361417

open OMA.Aux361417 Polynomial TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_361417.main := by
  refine ⟨R, inferInstance, inferInstance, finType, nil_prime, reduced nil_prime,
    ⟨pp, pp_assoc, pp_ne⟩, ?_, sec, ?_, ?_, ?_⟩
  · refine ⟨(Ideal.quotientEquivAlgOfEq ℂ nil_eq_ker).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := fstHom ℂ P M) ?_)⟩
    intro p
    exact ⟨inl p, rfl⟩
  · intro a
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [sec_mk, Ideal.Quotient.eq, mem_nil]
    simp
  · rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      rintro x ⟨a, rfl⟩ hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hx' : (sec (Ideal.Quotient.mk _ r)) ∈ nilradical R := hx
      change sec (Ideal.Quotient.mk _ r) = 0
      rw [sec_mk] at hx' ⊢
      rw [mem_nil] at hx'
      simp only [fst_inl] at hx'
      rw [hx']; simp
    · rw [Submodule.codisjoint_iff_exists_add_eq]
      intro z
      refine ⟨inl z.fst, z - inl z.fst, ⟨Ideal.Quotient.mk _ z, sec_mk z⟩, ?_, by simp⟩
      change z - inl z.fst ∈ nilradical R
      rw [mem_nil]; simp
  · rw [eq_bot_iff, pow_two, Ideal.mul_le]
    intro r hr s hs
    rw [mem_nil] at hr hs
    rw [sq_zero r s hr hs]
    exact Submodule.zero_mem _
