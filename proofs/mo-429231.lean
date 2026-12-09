import OMAStatements.S_mo_429231

/-!
# Disproof of MathOverflow 429231

We disprove the uniform etale lifting question (MathOverflow 429231) using the
complex projective line `X = Y = Q = Proj C[x_0, x_1]`, the cyclic group
`G = Multiplicative (ZMod 2)` acting via `[x_0 : x_1] -> [x_0 : -x_1]`, the
categorical quotient `pi([x_0 : x_1]) = [x_0^2 : x_1^2]`, and the identity
morphism `g_0 = id` inside the translation family
`g_c([x_0 : x_1]) = [x_0 : x_1 - c x_0]`.

By joint continuity in the complex analytic topology and the tube lemma, every
compact-open neighborhood `W` of `g_0` contains `g_c` for all sufficiently small
`c`. Given any connected quasi-projective variety `U` and any etale morphism
`h : U -> X`, open image of flat finitely presented morphisms together with
Hilbert's Nullstellensatz produces a small complex parameter `c` in the image
and an infinitesimal lift to `Spec C[eps]/(eps^2)` sending the affine coordinate
to `c + eps`. Any factorization of `h >> g_c` through `pi` would then yield a
square root of `eps` in `C[eps]/(eps^2)`, a contradiction.
-/

namespace Mo429231Proof

open AlgebraicGeometry CategoryTheory Polynomial

/-! ### Section 1: Even polynomials and the squaring map `ℂ[X] → ℂ[X]` -/

private noncomputable def sqAlg : ℂ[X] →ₐ[ℂ] ℂ[X] :=
  Polynomial.aeval (X ^ 2 : ℂ[X])

private noncomputable def negAlg : ℂ[X] →ₐ[ℂ] ℂ[X] :=
  Polynomial.aeval (-X : ℂ[X])

private lemma sqAlg_apply (p : ℂ[X]) : sqAlg p = p.comp (X ^ 2) := by
  rw [sqAlg, aeval_eq_sum_range, comp, eval₂_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ => by rw [Algebra.smul_def, algebraMap_eq]

private lemma negAlg_apply (p : ℂ[X]) : negAlg p = p.comp (-X) := by
  rw [negAlg, aeval_eq_sum_range, comp, eval₂_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ => by rw [Algebra.smul_def, algebraMap_eq]

private lemma sqAlg_monomial (n : ℕ) (a : ℂ) : sqAlg (monomial n a) = monomial (2 * n) a := by
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
  simp [sqAlg, ← pow_mul]

private lemma coeff_sqAlg_two_mul (p : ℂ[X]) (k : ℕ) : (sqAlg p).coeff (2 * k) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [sqAlg_monomial, coeff_monomial, coeff_monomial]
    by_cases h : n = k <;> simp [h]

private lemma sqAlg_injective : Function.Injective sqAlg := fun p q hpq => by
  ext k
  rw [← coeff_sqAlg_two_mul p k, ← coeff_sqAlg_two_mul q k, hpq]

private lemma negAlg_sqAlg (p : ℂ[X]) : negAlg (sqAlg p) = sqAlg p :=
  AlgHom.congr_fun (Polynomial.algHom_ext (show (negAlg.comp sqAlg) X = sqAlg X by
    simp [negAlg, sqAlg])) p

private lemma negAlg_negAlg (p : ℂ[X]) : negAlg (negAlg p) = p :=
  AlgHom.congr_fun (Polynomial.algHom_ext (show (negAlg.comp negAlg) X = AlgHom.id ℂ ℂ[X] X by
    simp [negAlg])) p

private lemma coeff_negAlg (p : ℂ[X]) (n : ℕ) :
    (negAlg p).coeff n = (-1 : ℂ) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq, mul_add]
  | monomial m a =>
    have hmon : negAlg (monomial m a) = monomial m ((-1 : ℂ) ^ m * a) := by
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hneg : (-X : ℂ[X]) = C (-1 : ℂ) * X := by simp
      rw [show negAlg X = -X from aeval_X (-X), show negAlg (C a) = C a from aeval_C _ a,
        hneg, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, mul_comm a]
    rw [hmon, coeff_monomial, coeff_monomial]
    by_cases h : m = n
    · subst h; simp
    · simp [h]

private noncomputable def evenPart (p : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), monomial k (p.coeff (2 * k))

private lemma sqAlg_evenPart_of_negAlg_eq {p : ℂ[X]} (hp : negAlg p = p) :
    sqAlg (evenPart p) = p := by
  ext n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [coeff_sqAlg_two_mul, evenPart, finsetSum_coeff]
    simp only [coeff_monomial]
    by_cases hk : k ∈ Finset.range (p.natDegree + 1)
    · rw [Finset.sum_eq_single k (fun b _ hb => if_neg hb) (fun h => False.elim (h hk)), if_pos rfl]
    · rw [Finset.sum_eq_zero fun b hb => if_neg (fun (h : b = k) => hk (h ▸ hb))]
      rw [Finset.mem_range, not_lt] at hk
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · have hodd : p.coeff (2 * k + 1) = 0 := by
      have hc := congrArg (fun q : ℂ[X] => q.coeff (2 * k + 1)) hp
      rw [coeff_negAlg, pow_add, pow_mul] at hc
      norm_num at hc
      have h2 : (2 : ℂ) * p.coeff (2 * k + 1) = 0 := by linear_combination -hc
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hodd, evenPart, map_sum, finsetSum_coeff]
    exact Finset.sum_eq_zero fun j _ => by
      rw [sqAlg_monomial, coeff_monomial, if_neg (by omega)]

private lemma mem_range_sqAlg_iff (p : ℂ[X]) : p ∈ Set.range sqAlg ↔ negAlg p = p :=
  ⟨fun ⟨q, hq⟩ => hq ▸ negAlg_sqAlg q, fun hp => ⟨evenPart p, sqAlg_evenPart_of_negAlg_eq hp⟩⟩

private lemma mul_negAlg_mem_range (p : ℂ[X]) : p * negAlg p ∈ Set.range sqAlg := by
  rw [mem_range_sqAlg_iff, map_mul, negAlg_negAlg, mul_comm]

private lemma eval_sqAlg (p : ℂ[X]) (z : ℂ) : (sqAlg p).eval z = p.eval (z ^ 2) := by
  rw [sqAlg_apply, eval_comp, eval_pow, eval_X]

private lemma eval_negAlg (p : ℂ[X]) (z : ℂ) : (negAlg p).eval z = p.eval (-z) := by
  rw [negAlg_apply, eval_comp, eval_neg, eval_X]

private lemma prime_polyC_cases (q : PrimeSpectrum ℂ[X]) :
    q.asIdeal = ⊥ ∨ ∃ a : ℂ, q.asIdeal = Ideal.span {X - C a} := by
  by_cases hbot : q.asIdeal = ⊥
  · exact Or.inl hbot
  · right
    let g : ℂ[X] := Submodule.IsPrincipal.generator q.asIdeal
    have hg : q.asIdeal = Ideal.span {g} :=
      (Submodule.IsPrincipal.span_singleton_generator q.asIdeal).symm
    have hgp : Prime g := by
      have hpr := q.isPrime
      rwa [hg, Ideal.span_singleton_prime (fun h0 => hbot (by simp [hg, h0]))] at hpr
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root g (degree_pos_of_irreducible hgp.irreducible).ne'
    obtain ⟨u, hu⟩ := dvd_iff_isRoot.mpr ha
    have hunit : IsUnit u := (hgp.irreducible.isUnit_or_isUnit hu).resolve_left
      (Polynomial.not_isUnit_X_sub_C a)
    exact ⟨a, by rw [hg, hu, Ideal.span_singleton_mul_right_unit hunit]⟩

private noncomputable def maxPtC (a : ℂ) : PrimeSpectrum ℂ[X] :=
  ⟨Ideal.span {X - C a},
    (Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero a)).mpr
      (Polynomial.irreducible_X_sub_C a).prime⟩

private lemma mem_maxPtC_iff (a : ℂ) (p : ℂ[X]) :
    p ∈ (maxPtC a).asIdeal ↔ p.eval a = 0 := by
  change p ∈ Ideal.span {X - C a} ↔ _
  rw [Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot]

private lemma comap_sqAlg_maxPtC (a : ℂ) :
    PrimeSpectrum.comap sqAlg.toRingHom (maxPtC a) = maxPtC (a ^ 2) := by
  ext p
  change sqAlg p ∈ (maxPtC a).asIdeal ↔ p ∈ (maxPtC (a ^ 2)).asIdeal
  rw [mem_maxPtC_iff, mem_maxPtC_iff, eval_sqAlg]

private lemma comap_negAlg_maxPtC (a : ℂ) :
    PrimeSpectrum.comap negAlg.toRingHom (maxPtC a) = maxPtC (-a) := by
  ext p
  change negAlg p ∈ (maxPtC a).asIdeal ↔ p ∈ (maxPtC (-a)).asIdeal
  rw [mem_maxPtC_iff, mem_maxPtC_iff, eval_negAlg]

private lemma comap_sqAlg_bot :
    PrimeSpectrum.comap sqAlg.toRingHom ⟨⊥, Ideal.isPrime_bot⟩ = ⟨⊥, Ideal.isPrime_bot⟩ := by
  ext p
  change sqAlg p = 0 ↔ p = 0
  exact ⟨fun h => sqAlg_injective (h.trans (map_zero sqAlg).symm), fun h => by simp [h]⟩

private lemma comap_sqAlg_surjective :
    Function.Surjective (PrimeSpectrum.comap sqAlg.toRingHom) := by
  intro q
  rcases prime_polyC_cases q with hq | ⟨b, hq⟩
  · exact ⟨⟨⊥, Ideal.isPrime_bot⟩, by rw [comap_sqAlg_bot]; exact PrimeSpectrum.ext hq.symm⟩
  · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq b (n := 2) (by omega)
    exact ⟨maxPtC a, by rw [comap_sqAlg_maxPtC, ha]; exact PrimeSpectrum.ext hq.symm⟩

private lemma comap_sqAlg_eq_iff (p q : PrimeSpectrum ℂ[X]) :
    PrimeSpectrum.comap sqAlg.toRingHom p = PrimeSpectrum.comap sqAlg.toRingHom q ↔
      p = q ∨ PrimeSpectrum.comap negAlg.toRingHom p = q := by
  constructor
  · intro h
    rcases prime_polyC_cases p with hp | ⟨a, hp⟩ <;>
      rcases prime_polyC_cases q with hq | ⟨b, hq⟩
    · exact Or.inl (PrimeSpectrum.ext (hp.trans hq.symm))
    · have hp' : p = ⟨⊥, Ideal.isPrime_bot⟩ := PrimeSpectrum.ext hp
      have hq' : q = maxPtC b := PrimeSpectrum.ext hq
      rw [hp', hq', comap_sqAlg_bot, comap_sqAlg_maxPtC] at h
      have hmem : X - C (b ^ 2) ∈ (⊥ : Ideal ℂ[X]) := by
        have hid : (⊥ : Ideal ℂ[X]) = (maxPtC (b ^ 2)).asIdeal :=
          congrArg PrimeSpectrum.asIdeal h
        rw [hid]
        exact Ideal.subset_span rfl
      exact False.elim (Polynomial.X_sub_C_ne_zero (b ^ 2) hmem)
    · have hp' : p = maxPtC a := PrimeSpectrum.ext hp
      have hq' : q = ⟨⊥, Ideal.isPrime_bot⟩ := PrimeSpectrum.ext hq
      rw [hp', hq', comap_sqAlg_bot, comap_sqAlg_maxPtC] at h
      have hmem : X - C (a ^ 2) ∈ (⊥ : Ideal ℂ[X]) := by
        have hid : (maxPtC (a ^ 2)).asIdeal = (⊥ : Ideal ℂ[X]) :=
          congrArg PrimeSpectrum.asIdeal h
        rw [← hid]
        exact Ideal.subset_span rfl
      exact False.elim (Polynomial.X_sub_C_ne_zero (a ^ 2) hmem)
    · have hp' : p = maxPtC a := PrimeSpectrum.ext hp
      have hq' : q = maxPtC b := PrimeSpectrum.ext hq
      rw [hp', hq', comap_sqAlg_maxPtC, comap_sqAlg_maxPtC] at h
      have hab : a ^ 2 = b ^ 2 := by
        have hmem : X - C (a ^ 2) ∈ (maxPtC (b ^ 2)).asIdeal := by
          rw [← congrArg PrimeSpectrum.asIdeal h]
          exact Ideal.subset_span rfl
        rw [mem_maxPtC_iff, eval_sub, eval_X, eval_C, sub_eq_zero] at hmem
        exact hmem.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab with rfl | rfl
      · exact Or.inl (hp'.trans hq'.symm)
      · exact Or.inr (by rw [hp', hq', comap_negAlg_maxPtC, neg_neg])
  · rintro (rfl | rfl)
    · rfl
    · ext r
      change sqAlg r ∈ p.asIdeal ↔ negAlg (sqAlg r) ∈ p.asIdeal
      rw [negAlg_sqAlg]

private lemma comap_sqAlg_isClosedMap :
    IsClosedMap (PrimeSpectrum.comap sqAlg.toRingHom) := by
  intro Z hZ
  rw [PrimeSpectrum.isClosed_iff_zeroLocus_ideal] at hZ
  obtain ⟨I, rfl⟩ := hZ
  let g : ℂ[X] := Submodule.IsPrincipal.generator I
  have hI : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  obtain ⟨w, hw⟩ := mul_negAlg_mem_range g
  suffices himg : PrimeSpectrum.comap sqAlg.toRingHom '' PrimeSpectrum.zeroLocus (I : Set ℂ[X]) =
      PrimeSpectrum.zeroLocus ({w} : Set ℂ[X]) by
    rw [himg]
    exact PrimeSpectrum.isClosed_zeroLocus _
  ext q
  simp only [Set.mem_image, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
    SetLike.mem_coe, hI, SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
  constructor
  · rintro ⟨p, hgp, rfl⟩
    change sqAlg w ∈ p.asIdeal
    rw [hw]
    exact Ideal.mul_mem_right _ _ hgp
  · intro hwq
    obtain ⟨p, rfl⟩ := comap_sqAlg_surjective q
    change sqAlg w ∈ p.asIdeal at hwq
    rw [hw] at hwq
    rcases p.isPrime.mem_or_mem hwq with h1 | h2
    · exact ⟨p, h1, rfl⟩
    · exact ⟨PrimeSpectrum.comap negAlg.toRingHom p, h2,
        ((comap_sqAlg_eq_iff _ _).mpr (Or.inr rfl)).symm⟩

private lemma comap_sqAlg_isQuotientMap :
    Topology.IsQuotientMap (PrimeSpectrum.comap sqAlg.toRingHom) :=
  comap_sqAlg_isClosedMap.isQuotientMap
    (PrimeSpectrum.continuous_comap sqAlg.toRingHom) comap_sqAlg_surjective

private lemma powers_le_comap_sq (f : ℂ[X]) :
    Submonoid.powers f ≤ Submonoid.comap sqAlg.toRingHom (Submonoid.powers (sqAlg f)) :=
  Submonoid.powers_le.mpr (Submonoid.mem_powers (sqAlg f))

private lemma powers_le_comap_neg_sq (f : ℂ[X]) :
    Submonoid.powers (sqAlg f) ≤ Submonoid.comap negAlg.toRingHom (Submonoid.powers (sqAlg f)) :=
  Submonoid.powers_le.mpr (by
    change negAlg (sqAlg f) ∈ Submonoid.powers (sqAlg f)
    rw [negAlg_sqAlg]
    exact Submonoid.mem_powers (sqAlg f))

private lemma loc_sqAlg_injective (f : ℂ[X]) (A B : Type) [CommRing A] [Algebra ℂ[X] A]
    [IsLocalization.Away f A] [CommRing B] [Algebra ℂ[X] B]
    [IsLocalization.Away (sqAlg f) B] :
    Function.Injective (IsLocalization.map (S := A) (M := Submonoid.powers f)
      (T := Submonoid.powers (sqAlg f)) B sqAlg.toRingHom (powers_le_comap_sq f)) := by
  let ψ := IsLocalization.map (S := A) (M := Submonoid.powers f)
    (T := Submonoid.powers (sqAlg f)) B sqAlg.toRingHom (powers_le_comap_sq f)
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨⟨p, s⟩, hpa⟩ := IsLocalization.surj (Submonoid.powers f) a
  obtain ⟨k, hsk⟩ := s.2
  have hpa' : a * algebraMap ℂ[X] A (f ^ k) = algebraMap ℂ[X] A p := by
    simpa only [← hsk] using hpa
  have hψp : ψ (algebraMap ℂ[X] A p) = 0 := by rw [← hpa', map_mul, ha, zero_mul]
  rw [IsLocalization.map_eq] at hψp
  obtain ⟨s', hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (sqAlg f)) B (sqAlg p)).mp hψp
  obtain ⟨m, hsm⟩ := s'.2
  have hm' : sqAlg f ^ m * sqAlg p = 0 := by simpa only [← hsm] using hm
  rw [← map_pow, ← map_mul] at hm'
  have hfm : f ^ m * p = 0 := sqAlg_injective (hm'.trans (map_zero sqAlg).symm)
  have hap : algebraMap ℂ[X] A p = 0 :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers f) A p).mpr
      ⟨(⟨f ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers f), hfm⟩
  exact (IsLocalization.map_units A (⟨f ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers f)).mul_right_cancel
    (by rw [hpa', hap, zero_mul])

private lemma loc_sqAlg_surj_inv (f : ℂ[X]) (A B : Type) [CommRing A] [Algebra ℂ[X] A]
    [IsLocalization.Away f A] [CommRing B] [Algebra ℂ[X] B]
    [IsLocalization.Away (sqAlg f) B] (b : B)
    (hb : IsLocalization.map (S := B) (M := Submonoid.powers (sqAlg f))
      (T := Submonoid.powers (sqAlg f)) B negAlg.toRingHom (powers_le_comap_neg_sq f) b = b) :
    ∃ a : A, IsLocalization.map (S := A) (M := Submonoid.powers f)
      (T := Submonoid.powers (sqAlg f)) B sqAlg.toRingHom (powers_le_comap_sq f) a = b := by
  let σB := IsLocalization.map (S := B) (M := Submonoid.powers (sqAlg f))
    (T := Submonoid.powers (sqAlg f)) B negAlg.toRingHom (powers_le_comap_neg_sq f)
  obtain ⟨⟨q, s⟩, hqb⟩ := IsLocalization.surj (Submonoid.powers (sqAlg f)) b
  obtain ⟨k, hsk⟩ := s.2
  have hqb' : b * algebraMap ℂ[X] B (sqAlg f ^ k) = algebraMap ℂ[X] B q := by
    simpa only [← hsk] using hqb
  have hσq : σB (algebraMap ℂ[X] B q) = algebraMap ℂ[X] B q := by
    have h1 := congrArg σB hqb'
    have hpow : σB (algebraMap ℂ[X] B (sqAlg f ^ k)) = algebraMap ℂ[X] B (sqAlg f ^ k) := by
      rw [IsLocalization.map_eq (powers_le_comap_neg_sq f) (sqAlg f ^ k)]
      change algebraMap ℂ[X] B (negAlg (sqAlg f ^ k)) = _
      rw [map_pow, negAlg_sqAlg]
    rw [map_mul, hb, hpow] at h1
    exact h1.symm.trans hqb'
  rw [IsLocalization.map_eq] at hσq
  obtain ⟨s', hm⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers (sqAlg f)) B).mp hσq
  obtain ⟨m, hsm⟩ := s'.2
  have hm' : sqAlg f ^ m * negAlg q = sqAlg f ^ m * q := by
    rw [← hsm] at hm; exact hm
  have hinv : negAlg ((sqAlg f) ^ m * q) = (sqAlg f) ^ m * q := by
    rw [map_mul, map_pow, negAlg_sqAlg]
    exact hm'
  obtain ⟨p, hp⟩ := (mem_range_sqAlg_iff _).mpr hinv
  let ψ := IsLocalization.map (S := A) (M := Submonoid.powers f)
    (T := Submonoid.powers (sqAlg f)) B sqAlg.toRingHom (powers_le_comap_sq f)
  let sf : Submonoid.powers f := ⟨f ^ (m + k), ⟨m + k, rfl⟩⟩
  let ssq : Submonoid.powers (sqAlg f) := ⟨(sqAlg f) ^ (m + k), ⟨m + k, rfl⟩⟩
  refine ⟨IsLocalization.mk' A p sf, ?_⟩
  apply (IsLocalization.map_units B ssq).mul_right_cancel
  calc
    ψ (IsLocalization.mk' A p sf) * algebraMap ℂ[X] B ((sqAlg f) ^ (m + k))
      = ψ (IsLocalization.mk' A p sf * algebraMap ℂ[X] A (f ^ (m + k))) := by
        rw [map_mul, IsLocalization.map_eq]
        exact congrArg (ψ (IsLocalization.mk' A p sf) * algebraMap ℂ[X] B ·)
          (map_pow sqAlg f (m + k)).symm
    _ = ψ (algebraMap ℂ[X] A p) := by rw [IsLocalization.mk'_spec A p sf]
    _ = algebraMap ℂ[X] B (sqAlg p) := IsLocalization.map_eq _ p
    _ = algebraMap ℂ[X] B ((sqAlg f) ^ m) * algebraMap ℂ[X] B q := by rw [hp, map_mul]
    _ = algebraMap ℂ[X] B ((sqAlg f) ^ m) * (b * algebraMap ℂ[X] B ((sqAlg f) ^ k)) := by
        rw [← hqb']
    _ = b * algebraMap ℂ[X] B ((sqAlg f) ^ (m + k)) := by rw [pow_add, map_mul]; ring

/-! ### Section 2: Universal categorical quotient for `Spec ℂ[X] ⟶ Spec ℂ[X]` (`X ↦ X²`) -/

private noncomputable abbrev A1 : Scheme.{0} := Spec (CommRingCat.of ℂ[X])

private noncomputable def sqSpec : A1 ⟶ A1 :=
  Spec.map (CommRingCat.ofHom sqAlg.toRingHom)

private noncomputable def negSpec : A1 ⟶ A1 :=
  Spec.map (CommRingCat.ofHom negAlg.toRingHom)

private lemma negSpec_comp_sqSpec : negSpec ≫ sqSpec = sqSpec := by
  rw [negSpec, sqSpec, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext negAlg_sqAlg))

private lemma preimage_comp_eq {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens) :
    f ⁻¹ᵁ (g ⁻¹ᵁ U) = (f ≫ g) ⁻¹ᵁ U := rfl

private lemma sqSpec_preimage_basicOpen (f : ℂ[X]) :
    sqSpec ⁻¹ᵁ PrimeSpectrum.basicOpen f = PrimeSpectrum.basicOpen (sqAlg f) :=
  PrimeSpectrum.comap_basicOpen sqAlg.toRingHom f

private lemma sqSpec_app_basicOpen_inj (f : ℂ[X]) :
    Function.Injective (sqSpec.app (PrimeSpectrum.basicOpen f)).hom := by
  let U' : A1.Opens := PrimeSpectrum.basicOpen f
  let V' : A1.Opens := PrimeSpectrum.basicOpen (sqAlg f)
  have hUV : V' = sqSpec ⁻¹ᵁ U' := (sqSpec_preimage_basicOpen f).symm
  let _ : Algebra ℂ[X] Γ(A1, U') :=
    StructureSheaf.openAlgebra ℂ[X] (Opposite.op (PrimeSpectrum.basicOpen f))
  let _ : Algebra ℂ[X] Γ(A1, V') :=
    StructureSheaf.openAlgebra ℂ[X] (Opposite.op (PrimeSpectrum.basicOpen (sqAlg f)))
  have _ : IsLocalization.Away f Γ(A1, U') :=
    StructureSheaf.IsLocalization.to_basicOpen ℂ[X] f
  have _ : IsLocalization.Away (sqAlg f) Γ(A1, V') :=
    StructureSheaf.IsLocalization.to_basicOpen ℂ[X] (sqAlg f)
  let ψ : Γ(A1, U') →+* Γ(A1, V') := IsLocalization.map (S := Γ(A1, U'))
    (M := Submonoid.powers f) (T := Submonoid.powers (sqAlg f))
    Γ(A1, V') sqAlg.toRingHom (powers_le_comap_sq f)
  have hφ : (sqSpec.appLE U' V' hUV.le).hom = ψ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f) (S := Γ(A1, U'))
    refine RingHom.ext fun p : ℂ[X] => ?_
    change (sqSpec.appLE U' V' hUV.le).hom (algebraMap ℂ[X] Γ(A1, U') p) =
      ψ (algebraMap ℂ[X] Γ(A1, U') p)
    rw [IsLocalization.map_eq (powers_le_comap_sq f) p]
    have hcomm : (Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv ≫
        A1.presheaf.map (homOfLE (le_top : U' ≤ ⊤)).op ≫ sqSpec.appLE U' V' hUV.le =
        CommRingCat.ofHom sqAlg.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv ≫
          A1.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op := by
      have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom sqAlg.toRingHom)
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE, ← Category.assoc]
      exact (congrArg (· ≫ A1.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op) hnat.symm).trans
        (Category.assoc _ _ _)
    exact ConcreteCategory.congr_hom hcomm p
  intro x y hxy
  apply loc_sqAlg_injective f Γ(A1, U') Γ(A1, V')
  change ψ x = ψ y
  rw [← hφ]
  change (A1.presheaf.map (homOfLE hUV.le).op).hom ((sqSpec.app U').hom x) =
    (A1.presheaf.map (homOfLE hUV.le).op).hom ((sqSpec.app U').hom y)
  rw [hxy]

private lemma negSpec_preimage_sq (Ω : A1.Opens) :
    sqSpec ⁻¹ᵁ Ω ≤ negSpec ⁻¹ᵁ (sqSpec ⁻¹ᵁ Ω) := by
  change sqSpec ⁻¹ᵁ Ω ≤ (negSpec ≫ sqSpec) ⁻¹ᵁ Ω
  rw [negSpec_comp_sqSpec]

private lemma sqSpec_app_basicOpen_surj_inv (f : ℂ[X])
    (s : Γ(A1, sqSpec ⁻¹ᵁ PrimeSpectrum.basicOpen f))
    (hs : (negSpec.appLE (sqSpec ⁻¹ᵁ PrimeSpectrum.basicOpen f)
      (sqSpec ⁻¹ᵁ PrimeSpectrum.basicOpen f) (negSpec_preimage_sq _)).hom s = s) :
    ∃ a : Γ(A1, PrimeSpectrum.basicOpen f),
      (sqSpec.app (PrimeSpectrum.basicOpen f)).hom a = s := by
  let U' : A1.Opens := PrimeSpectrum.basicOpen f
  let V' : A1.Opens := PrimeSpectrum.basicOpen (sqAlg f)
  have hUV : V' = sqSpec ⁻¹ᵁ U' := (sqSpec_preimage_basicOpen f).symm
  have hleV : V' ≤ negSpec ⁻¹ᵁ V' := by rw [hUV]; exact negSpec_preimage_sq U'
  let _ : Algebra ℂ[X] Γ(A1, U') :=
    StructureSheaf.openAlgebra ℂ[X] (Opposite.op (PrimeSpectrum.basicOpen f))
  let _ : Algebra ℂ[X] Γ(A1, V') :=
    StructureSheaf.openAlgebra ℂ[X] (Opposite.op (PrimeSpectrum.basicOpen (sqAlg f)))
  have _ : IsLocalization.Away f Γ(A1, U') :=
    StructureSheaf.IsLocalization.to_basicOpen ℂ[X] f
  have _ : IsLocalization.Away (sqAlg f) Γ(A1, V') :=
    StructureSheaf.IsLocalization.to_basicOpen ℂ[X] (sqAlg f)
  let ψ : Γ(A1, U') →+* Γ(A1, V') := IsLocalization.map (S := Γ(A1, U'))
    (M := Submonoid.powers f) (T := Submonoid.powers (sqAlg f))
    Γ(A1, V') sqAlg.toRingHom (powers_le_comap_sq f)
  let σV : Γ(A1, V') →+* Γ(A1, V') := IsLocalization.map (S := Γ(A1, V'))
    (M := Submonoid.powers (sqAlg f)) (T := Submonoid.powers (sqAlg f))
    Γ(A1, V') negAlg.toRingHom (powers_le_comap_neg_sq f)
  have hφ : (sqSpec.appLE U' V' hUV.le).hom = ψ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f) (S := Γ(A1, U'))
    refine RingHom.ext fun p : ℂ[X] => ?_
    change (sqSpec.appLE U' V' hUV.le).hom (algebraMap ℂ[X] Γ(A1, U') p) =
      ψ (algebraMap ℂ[X] Γ(A1, U') p)
    rw [IsLocalization.map_eq (powers_le_comap_sq f) p]
    have hcomm : (Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv ≫
        A1.presheaf.map (homOfLE (le_top : U' ≤ ⊤)).op ≫ sqSpec.appLE U' V' hUV.le =
        CommRingCat.ofHom sqAlg.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv ≫
          A1.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op := by
      have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom sqAlg.toRingHom)
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE, ← Category.assoc]
      exact (congrArg (· ≫ A1.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op) hnat.symm).trans
        (Category.assoc _ _ _)
    exact ConcreteCategory.congr_hom hcomm p
  have hσ : (negSpec.appLE V' V' hleV).hom = σV := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (sqAlg f)) (S := Γ(A1, V'))
    refine RingHom.ext fun p : ℂ[X] => ?_
    change (negSpec.appLE V' V' hleV).hom (algebraMap ℂ[X] Γ(A1, V') p) =
      σV (algebraMap ℂ[X] Γ(A1, V') p)
    rw [IsLocalization.map_eq (powers_le_comap_neg_sq f) p]
    have hcomm : (Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv ≫
        A1.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op ≫ negSpec.appLE V' V' hleV =
        CommRingCat.ofHom negAlg.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv ≫
          A1.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op := by
      have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom negAlg.toRingHom)
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE, ← Category.assoc]
      exact (congrArg (· ≫ A1.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op) hnat.symm).trans
        (Category.assoc _ _ _)
    exact ConcreteCategory.congr_hom hcomm p
  let resIso := A1.presheaf.mapIso (eqToIso hUV).op
  have hsV : σV (resIso.hom.hom s) = resIso.hom.hom s := by
    rw [← hσ]
    have hcomm : A1.presheaf.map (homOfLE hUV.le).op ≫ negSpec.appLE V' V' hleV =
        negSpec.appLE (sqSpec ⁻¹ᵁ U') (sqSpec ⁻¹ᵁ U') (negSpec_preimage_sq U') ≫
          A1.presheaf.map (homOfLE hUV.le).op := by
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
    exact (ConcreteCategory.congr_hom hcomm s).trans (congrArg resIso.hom.hom hs)
  obtain ⟨a, ha⟩ := loc_sqAlg_surj_inv f Γ(A1, U') Γ(A1, V') (resIso.hom.hom s) hsV
  change ψ a = resIso.hom.hom s at ha
  rw [← hφ] at ha
  refine ⟨a, ?_⟩
  have hcomp : sqSpec.appLE U' V' hUV.le ≫ resIso.inv = sqSpec.app U' := by
    change (sqSpec.app U' ≫ A1.presheaf.map (homOfLE hUV.le).op) ≫
      A1.presheaf.map (eqToHom hUV.symm).op = sqSpec.app U'
    rw [Category.assoc, ← Functor.map_comp,
      show (homOfLE hUV.le).op ≫ (eqToHom hUV.symm).op = 𝟙 _ from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have h1 : (sqSpec.appLE U' V' hUV.le ≫ resIso.inv).hom a =
      (resIso.hom ≫ resIso.inv).hom s := congrArg resIso.inv.hom ha
  rwa [hcomp, resIso.hom_inv_id, CommRingCat.id_apply] at h1

private lemma sqSpec_app_injective (Ω : A1.Opens) :
    Function.Injective (sqSpec.app Ω).hom := by
  intro x y hxy
  refine TopCat.Sheaf.eq_of_locally_eq' A1.sheaf
    (fun i : {f : ℂ[X] // PrimeSpectrum.basicOpen f ≤ Ω} => PrimeSpectrum.basicOpen i.1) Ω
    (fun i => homOfLE i.2) ?_ x y fun i => ?_
  · intro p hp
    obtain ⟨_, ⟨f, rfl⟩, hpf, hfΩ⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hp
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, hfΩ⟩, hpf⟩
  · apply sqSpec_app_basicOpen_inj i.1
    have hnat := ConcreteCategory.congr_hom (sqSpec.naturality (homOfLE i.2).op)
    exact (hnat x).symm.trans
      ((congrArg (A1.presheaf.map (homOfLE (sqSpec.preimage_mono i.2)).op).hom hxy).trans (hnat y))

private lemma sqSpec_app_surj_inv (Ω : A1.Opens) (s : Γ(A1, sqSpec ⁻¹ᵁ Ω))
    (hs : (negSpec.appLE (sqSpec ⁻¹ᵁ Ω) (sqSpec ⁻¹ᵁ Ω) (negSpec_preimage_sq Ω)).hom s = s) :
    ∃ a : Γ(A1, Ω), (sqSpec.app Ω).hom a = s := by
  let idx := {f : ℂ[X] // PrimeSpectrum.basicOpen f ≤ Ω}
  let Uf : idx → A1.Opens := fun i => PrimeSpectrum.basicOpen i.1
  have hcov : Ω ≤ ⨆ i : idx, Uf i := fun p hp => by
    obtain ⟨_, ⟨f, rfl⟩, hpf, hfΩ⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hp
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, hfΩ⟩, hpf⟩
  have hloc : ∀ i : idx, ∃ a : Γ(A1, Uf i),
      (sqSpec.app (Uf i)).hom a =
        (A1.presheaf.map (homOfLE (sqSpec.preimage_mono i.2)).op).hom s := fun i => by
    apply sqSpec_app_basicOpen_surj_inv i.1
    have hcomm : A1.presheaf.map (homOfLE (sqSpec.preimage_mono i.2)).op ≫
        negSpec.appLE (sqSpec ⁻¹ᵁ Uf i) (sqSpec ⁻¹ᵁ Uf i) (negSpec_preimage_sq (Uf i)) =
        negSpec.appLE (sqSpec ⁻¹ᵁ Ω) (sqSpec ⁻¹ᵁ Ω) (negSpec_preimage_sq Ω) ≫
          A1.presheaf.map (homOfLE (sqSpec.preimage_mono i.2)).op := by
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
    exact (ConcreteCategory.congr_hom hcomm s).trans
      (congrArg (A1.presheaf.map (homOfLE (sqSpec.preimage_mono i.2)).op).hom hs)
  choose sec hsec using hloc
  have hcompat : ∀ i j : idx,
      (A1.presheaf.map (homOfLE (inf_le_left : Uf i ⊓ Uf j ≤ Uf i)).op).hom (sec i) =
        (A1.presheaf.map (homOfLE (inf_le_right : Uf i ⊓ Uf j ≤ Uf j)).op).hom (sec j) :=
    fun i j => by
      apply sqSpec_app_injective (Uf i ⊓ Uf j)
      have h1 := ConcreteCategory.congr_hom
        (sqSpec.naturality (homOfLE (inf_le_left : Uf i ⊓ Uf j ≤ Uf i)).op) (sec i)
      have h2 := ConcreteCategory.congr_hom
        (sqSpec.naturality (homOfLE (inf_le_right : Uf i ⊓ Uf j ≤ Uf j)).op) (sec j)
      refine h1.symm.trans (Eq.trans ?_ h2)
      change (A1.presheaf.map
          (homOfLE (sqSpec.preimage_mono (inf_le_left : Uf i ⊓ Uf j ≤ Uf i))).op).hom
          ((sqSpec.app (Uf i)).hom (sec i)) =
        (A1.presheaf.map
          (homOfLE (sqSpec.preimage_mono (inf_le_right : Uf i ⊓ Uf j ≤ Uf j))).op).hom
          ((sqSpec.app (Uf j)).hom (sec j))
      rw [hsec i, hsec j]
      exact ConcreteCategory.congr_hom
        ((A1.presheaf.map_comp _ _).symm.trans (A1.presheaf.map_comp _ _)) s
  obtain ⟨a, ha, _⟩ := TopCat.Sheaf.existsUnique_gluing' A1.sheaf Uf Ω (fun i => homOfLE i.2)
    hcov sec hcompat
  refine ⟨a, ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq' A1.sheaf (fun i : idx => sqSpec ⁻¹ᵁ Uf i) (sqSpec ⁻¹ᵁ Ω)
    (fun i => homOfLE (sqSpec.preimage_mono i.2))
    (fun p hp => by
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov hp)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩)
    ((sqSpec.app Ω).hom a) s fun i => ?_
  have hnat := ConcreteCategory.congr_hom (sqSpec.naturality (homOfLE i.2).op) a
  exact hnat.trans ((congrArg (sqSpec.app (Uf i)).hom (ha i)).trans (hsec i))

private lemma affine_quotient_desc {Z : Scheme.{0}} (φ : A1 ⟶ Z)
    (hφ : negSpec ≫ φ = φ) : ∃! ψ : A1 ⟶ Z, sqSpec ≫ ψ = φ := by
  have hfiber : ∀ p q : A1, sqSpec.base p = sqSpec.base q → φ.base p = φ.base q := by
    intro p q hpq
    rcases (comap_sqAlg_eq_iff p q).mp hpq with rfl | rfl
    · rfl
    · exact (congrFun (congrArg (fun f : A1 ⟶ Z => (f.base : A1 → Z)) hφ) p).symm
  let ψfun : A1 → Z := fun q => φ.base (Classical.choose (comap_sqAlg_surjective q))
  have hψcomp : ∀ p : A1, ψfun (sqSpec.base p) = φ.base p := fun p =>
    hfiber _ p (Classical.choose_spec (comap_sqAlg_surjective (sqSpec.base p)))
  have hψcont : Continuous ψfun :=
    comap_sqAlg_isQuotientMap.continuous_iff.mpr
      (show Continuous (ψfun ∘ sqSpec.base) by
        rw [show ψfun ∘ sqSpec.base = φ.base from _root_.funext hψcomp]
        exact φ.continuous)
  let ψbase : A1.carrier ⟶ Z.carrier := TopCat.ofHom ⟨ψfun, hψcont⟩
  have hbase_eq : sqSpec.base ≫ ψbase = φ.base := TopCat.ext hψcomp
  have hpre : ∀ V : Z.Opens, sqSpec ⁻¹ᵁ (TopologicalSpace.Opens.map ψbase).obj V = φ ⁻¹ᵁ V :=
    fun V => TopologicalSpace.Opens.ext (Set.ext fun p =>
      show ψfun (sqSpec.base p) ∈ V ↔ φ.base p ∈ V by rw [hψcomp p])
  have hlift : ∀ (V : Z.Opens) (r : Γ(Z, V)),
      ∃ a : Γ(A1, (TopologicalSpace.Opens.map ψbase).obj V),
        (sqSpec.app ((TopologicalSpace.Opens.map ψbase).obj V)).hom a =
          (A1.presheaf.map (homOfLE (hpre V).le).op).hom ((φ.app V).hom r) := fun V r => by
    apply sqSpec_app_surj_inv
    have hgoal : φ.app V ≫ A1.presheaf.map (homOfLE (hpre V).le).op ≫
        negSpec.appLE _ _ (negSpec_preimage_sq _) =
        φ.app V ≫ A1.presheaf.map (homOfLE (hpre V).le).op := by
      have hc : ∀ {f1 f2 : A1 ⟶ Z} (h : f1 = f2)
          (e : sqSpec ⁻¹ᵁ (TopologicalSpace.Opens.map ψbase).obj V ≤ f1 ⁻¹ᵁ V),
          f1.appLE V _ e = f2.appLE V _ (h ▸ e) := by rintro _ _ rfl _; rfl
      have hle' : sqSpec ⁻¹ᵁ (TopologicalSpace.Opens.map ψbase).obj V ≤ (negSpec ≫ φ) ⁻¹ᵁ V :=
        (hpre V).le.trans (by rw [hφ])
      have hlhs : φ.app V ≫ A1.presheaf.map (homOfLE (hpre V).le).op ≫
          negSpec.appLE _ _ (negSpec_preimage_sq _) = (negSpec ≫ φ).appLE V _ hle' := by
        rw [Scheme.Hom.map_appLE, Scheme.Hom.comp_appLE]
      exact hlhs.trans (hc hφ hle')
    exact ConcreteCategory.congr_hom hgoal r
  let liftFn (V : Z.Opens) (r : Γ(Z, V)) :
      Γ(A1, (TopologicalSpace.Opens.map ψbase).obj V) :=
    Classical.choose (hlift V r)
  have hlift_spec (V : Z.Opens) (r : Γ(Z, V)) :
      (sqSpec.app ((TopologicalSpace.Opens.map ψbase).obj V)).hom (liftFn V r) =
        (A1.presheaf.map (homOfLE (hpre V).le).op).hom ((φ.app V).hom r) :=
    Classical.choose_spec (hlift V r)
  let ψring (V : Z.Opens) : Γ(Z, V) →+* Γ(A1, (TopologicalSpace.Opens.map ψbase).obj V) :=
    { toFun := liftFn V
      map_one' := sqSpec_app_injective _ (by rw [hlift_spec, map_one, map_one, map_one])
      map_zero' := sqSpec_app_injective _ (by rw [hlift_spec, map_zero, map_zero, map_zero])
      map_add' := fun x y => sqSpec_app_injective _ (by
        rw [hlift_spec, map_add, map_add, map_add, hlift_spec, hlift_spec])
      map_mul' := fun x y => sqSpec_app_injective _ (by
        rw [hlift_spec, map_mul, map_mul, map_mul, hlift_spec, hlift_spec]) }
  let ψapp (V : Z.Opensᵒᵖ) : Z.presheaf.obj V ⟶
      ((TopCat.Presheaf.pushforward _ ψbase).obj A1.presheaf).obj V :=
    @CommRingCat.ofHom Γ(Z, V.unop) Γ(A1, (TopologicalSpace.Opens.map ψbase).obj V.unop) _ _
      (ψring V.unop)
  let ψpre : A1.toPresheafedSpace ⟶ Z.toPresheafedSpace :=
    { base := ψbase
      c :=
        { app := ψapp
          naturality := fun {V W} i => CommRingCat.hom_ext (RingHom.ext fun r => by
            let ΩV := (TopologicalSpace.Opens.map ψbase).obj V.unop
            let ΩW := (TopologicalSpace.Opens.map ψbase).obj W.unop
            have hle : ΩW ≤ ΩV := fun _ hx => i.unop.le hx
            apply sqSpec_app_injective ΩW
            change (sqSpec.app ΩW).hom (liftFn W.unop ((Z.presheaf.map i).hom r)) =
              (sqSpec.app ΩW).hom ((A1.presheaf.map (homOfLE hle).op).hom (liftFn V.unop r))
            have hnat := ConcreteCategory.congr_hom (sqSpec.naturality (homOfLE hle).op)
              (liftFn V.unop r)
            have hl : (sqSpec.app ΩW).hom (liftFn W.unop ((Z.presheaf.map i).hom r)) =
                (A1.presheaf.map (homOfLE (hpre W.unop).le).op).hom
                  ((φ.app W.unop).hom ((Z.presheaf.map i).hom r)) := hlift_spec W.unop _
            have hr : (sqSpec.app ΩW).hom ((A1.presheaf.map (homOfLE hle).op).hom
                (liftFn V.unop r)) =
                (A1.presheaf.map (homOfLE (sqSpec.preimage_mono hle)).op).hom
                  ((A1.presheaf.map (homOfLE (hpre V.unop).le).op).hom ((φ.app V.unop).hom r)) :=
              hnat.symm.trans (congrArg
                (A1.presheaf.map (homOfLE (sqSpec.preimage_mono hle)).op).hom
                (hlift_spec V.unop r))
            refine hl.trans (Eq.trans ?_ hr.symm)
            have hφnat : (φ.app W.unop).hom ((Z.presheaf.map i).hom r) =
                (A1.presheaf.map (homOfLE (φ.preimage_mono i.unop.le)).op).hom
                  ((φ.app V.unop).hom r) :=
              ConcreteCategory.congr_hom (φ.naturality i) r
            rw [hφnat]
            exact ConcreteCategory.congr_hom
              ((A1.presheaf.map_comp _ _).symm.trans (A1.presheaf.map_comp _ _))
              ((φ.app V.unop).hom r)) } }
  have hpre_comp : sqSpec.toPshHom ≫ ψpre = φ.toPshHom := by
    apply PresheafedSpace.Hom.ext
    · refine NatTrans.ext (_root_.funext fun V => CommRingCat.hom_ext (RingHom.ext fun r => ?_))
      change (A1.presheaf.map (eqToHom (hpre V.unop).symm).op).hom
          ((sqSpec.app ((TopologicalSpace.Opens.map ψbase).obj V.unop)).hom (liftFn V.unop r)) =
        (φ.app V.unop).hom r
      rw [hlift_spec, ← CommRingCat.comp_apply, ← Functor.map_comp,
        show (homOfLE (hpre V.unop).le).op ≫ (eqToHom (hpre V.unop).symm).op = 𝟙 _ from
          Subsingleton.elim _ _,
        CategoryTheory.Functor.map_id, CommRingCat.id_apply]
    · exact hbase_eq
  have hlocal : ∀ q : A1, IsLocalHom (ψpre.stalkMap q).hom := by
    intro q
    obtain ⟨p, rfl⟩ := comap_sqAlg_surjective q
    refine ⟨fun {x} hx => ?_⟩
    have hmap : IsUnit ((sqSpec.toPshHom.stalkMap p).hom
        ((ψpre.stalkMap (sqSpec.base p)).hom x)) :=
      hx.map (sqSpec.toPshHom.stalkMap p).hom
    have hpt : φ.base p = ψpre.base (sqSpec.base p) := (hψcomp p).symm
    let spIso : Z.presheaf.stalk (φ.base p) ≅ Z.presheaf.stalk (ψpre.base (sqSpec.base p)) :=
      eqToIso (congrArg Z.presheaf.stalk hpt)
    let x' := spIso.inv.hom x
    have hxx' : spIso.hom.hom x' = x := by
      change (spIso.inv ≫ spIso.hom).hom x = x
      rw [spIso.inv_hom_id]; rfl
    have hstalk : (sqSpec.toPshHom.stalkMap p).hom ((ψpre.stalkMap (sqSpec.base p)).hom x) =
        (φ.toPshHom.stalkMap p).hom x' := by
      rw [← hxx']
      have hmor : spIso.hom ≫ ψpre.stalkMap (sqSpec.base p) ≫ sqSpec.toPshHom.stalkMap p =
          φ.toPshHom.stalkMap p := by
        rw [← PresheafedSpace.stalkMap.comp sqSpec.toPshHom ψpre p]
        exact (PresheafedSpace.stalkMap.congr_hom φ.toPshHom (sqSpec.toPshHom ≫ ψpre)
          hpre_comp.symm p).symm
      exact ConcreteCategory.congr_hom hmor x'
    rw [hstalk] at hmap
    have hux' : IsUnit x' := (φ.toLRSHom.prop p).map_nonunit x' hmap
    rw [← hxx']
    exact hux'.map spIso.hom.hom
  let ψ : A1 ⟶ Z := Scheme.Hom.mk (LocallyRingedSpace.Hom.mk ψpre hlocal)
  have hψ : sqSpec ≫ ψ = φ := by
    refine Scheme.Hom.ext hbase_eq fun V => ?_
    change (ψapp (Opposite.op V) ≫ sqSpec.app ((TopologicalSpace.Opens.map ψbase).obj V)) ≫
        A1.presheaf.map (eqToHom (hpre V).symm).op = φ.app V
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    change (A1.presheaf.map (eqToHom (hpre V).symm).op).hom
        ((sqSpec.app ((TopologicalSpace.Opens.map ψbase).obj V)).hom (liftFn V r)) =
      (φ.app V).hom r
    rw [hlift_spec, ← CommRingCat.comp_apply, ← Functor.map_comp,
      show (homOfLE (hpre V).le).op ≫ (eqToHom (hpre V).symm).op = 𝟙 _ from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id, CommRingCat.id_apply]
  refine ⟨ψ, hψ, fun ψ' hψ' => ?_⟩
  have hb' : ψ'.base = ψ.base := TopCat.ext fun q => by
    obtain ⟨p, rfl⟩ := comap_sqAlg_surjective q
    have h1 := congrFun (congrArg (fun f : A1 ⟶ Z => (f.base : A1 → Z)) hψ') p
    have h2 := congrFun (congrArg (fun f : A1 ⟶ Z => (f.base : A1 → Z)) hψ) p
    exact h1.trans h2.symm
  refine Scheme.Hom.ext hb' fun V => CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  apply sqSpec_app_injective
  have hgoal : ψ'.app V ≫ A1.presheaf.map (eqToHom (by rw [hb'])).op ≫ sqSpec.app (ψ ⁻¹ᵁ V) =
      ψ.app V ≫ sqSpec.app (ψ ⁻¹ᵁ V) := by
    have hc : ∀ {f1 f2 : A1 ⟶ Z} (h : f1 = f2) (e : sqSpec ⁻¹ᵁ ψ ⁻¹ᵁ V ≤ f1 ⁻¹ᵁ V),
        f1.appLE V _ e = f2.appLE V _ (h ▸ e) := by rintro _ _ rfl _; rfl
    have h1 := hc hψ' (by rw [hψ']; exact (hpre V).le)
    have h2 := hc hψ (by rw [hψ]; exact (hpre V).le)
    have hcomp : ψ'.app V ≫ A1.presheaf.map (eqToHom (by rw [hb'])).op ≫ sqSpec.app (ψ ⁻¹ᵁ V) =
        (sqSpec ≫ ψ').appLE V (sqSpec ⁻¹ᵁ ψ ⁻¹ᵁ V) (by rw [hψ']; exact (hpre V).le) := by
      rw [sqSpec.naturality, Scheme.Hom.comp_appLE]
      change ψ'.app V ≫ sqSpec.app (ψ' ⁻¹ᵁ V) ≫ A1.presheaf.map _ =
        (ψ'.app V ≫ A1.presheaf.map (homOfLE (le_refl _)).op) ≫
          sqSpec.app (ψ' ⁻¹ᵁ V) ≫ A1.presheaf.map _
      rw [show (homOfLE (le_refl (ψ' ⁻¹ᵁ V))).op = 𝟙 _ from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_id, Category.comp_id]
      exact congrArg (fun k => ψ'.app V ≫ sqSpec.app (ψ' ⁻¹ᵁ V) ≫ A1.presheaf.map k)
        (Subsingleton.elim _ _)
    have hcomp2 : ψ.app V ≫ sqSpec.app (ψ ⁻¹ᵁ V) =
        (sqSpec ≫ ψ).appLE V (sqSpec ⁻¹ᵁ ψ ⁻¹ᵁ V) (by rw [hψ]; exact (hpre V).le) := by
      rw [Scheme.Hom.comp_appLE]
      change ψ.app V ≫ sqSpec.app (ψ ⁻¹ᵁ V) =
        (ψ.app V ≫ A1.presheaf.map (homOfLE (le_refl _)).op) ≫
          sqSpec.app (ψ ⁻¹ᵁ V) ≫ A1.presheaf.map _
      rw [show (homOfLE (le_refl (ψ ⁻¹ᵁ V))).op = 𝟙 _ from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_id, Category.comp_id]
      refine congrArg (ψ.app V ≫ ·) ((Category.comp_id _).symm.trans
        (congrArg (sqSpec.app (ψ ⁻¹ᵁ V) ≫ ·) ?_))
      rw [← CategoryTheory.Functor.map_id A1.presheaf]
      exact congrArg A1.presheaf.map (Subsingleton.elim _ _)
    exact hcomp.trans (h1.trans (h2.symm.trans hcomp2.symm))
  exact ConcreteCategory.congr_hom hgoal r

private noncomputable def basicOpenX : A1.Opens := PrimeSpectrum.basicOpen (X : ℂ[X])

private lemma basicOpen_X_le_preimage :
    basicOpenX ≤ sqSpec ⁻¹ᵁ basicOpenX := by
  intro p hp
  change sqAlg X ∉ p.asIdeal
  rw [show sqAlg X = X * X by rw [show sqAlg X = X ^ 2 from aeval_X (X ^ 2), sq]]
  exact fun h => hp ((p.isPrime.mul_mem_iff_mem_or_mem.mp h).elim id id)

private lemma sqSpec_basicOpen_X_epi {Z : Scheme.{0}}
    (f1 f2 : (basicOpenX : Scheme.{0}) ⟶ Z)
    (heq : sqSpec.resLE basicOpenX basicOpenX basicOpen_X_le_preimage ≫ f1 =
      sqSpec.resLE basicOpenX basicOpenX basicOpen_X_le_preimage ≫ f2) :
    f1 = f2 := by
  let UX : A1.Opens := PrimeSpectrum.basicOpen (X : ℂ[X])
  have hUX : UX = sqSpec ⁻¹ᵁ UX := TopologicalSpace.Opens.ext (Set.ext fun p => by
    change X ∉ p.asIdeal ↔ sqAlg X ∉ p.asIdeal
    rw [show sqAlg X = X * X by rw [show sqAlg X = X ^ 2 from aeval_X (X ^ 2), sq]]
    exact ⟨fun h h2 => h ((p.isPrime.mul_mem_iff_mem_or_mem.mp h2).elim id id),
      fun h2 h => h2 (Ideal.mul_mem_left p.asIdeal X h)⟩)
  let g := sqSpec.resLE UX UX basicOpen_X_le_preimage
  have hgsurj : Function.Surjective g.base := by
    rintro ⟨q, hq⟩
    obtain ⟨p, rfl⟩ := comap_sqAlg_surjective q
    have hp : p ∈ UX := by rw [hUX]; exact hq
    refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
    exact congrFun (congrArg (fun k : (UX : Scheme.{0}) ⟶ A1 => (k.base : UX → A1))
      (Scheme.Hom.resLE_comp_ι sqSpec basicOpen_X_le_preimage)) ⟨p, hp⟩
  have hb : f1.base = f2.base := TopCat.ext fun x => by
    obtain ⟨y, rfl⟩ := hgsurj x
    exact congrFun (congrArg (fun k : (UX : Scheme.{0}) ⟶ Z => (k.base : UX → Z)) heq) y
  refine Scheme.Hom.ext hb fun V => CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  let W : (UX : Scheme.{0}).Opens := f2 ⁻¹ᵁ V
  have preim_img : ∀ T : (UX : Scheme.{0}).Opens, UX.ι ⁻¹ᵁ (UX.ι ''ᵁ T) = T := fun T =>
    TopologicalSpace.Opens.ext (Set.preimage_image_eq _ Subtype.val_injective)
  have hg_inj : Function.Injective (g.app W).hom := by
    intro a b hab
    let Ω : A1.Opens := UX.ι ''ᵁ W
    have hWpre : UX.ι ⁻¹ᵁ Ω = W := preim_img W
    have hΩpre : UX.ι ''ᵁ (g ⁻¹ᵁ W) = sqSpec ⁻¹ᵁ Ω := by
      ext p
      change (∃ y : UX, y ∈ g ⁻¹ᵁ W ∧ y.1 = p) ↔ ∃ q : UX, q ∈ W ∧ q.1 = sqSpec.base p
      constructor
      · rintro ⟨⟨y, hy⟩, hyW, rfl⟩
        have hgy : (g.base ⟨y, hy⟩).1 = sqSpec.base y :=
          congrFun (congrArg (fun k : (UX : Scheme.{0}) ⟶ A1 => (k.base : UX → A1))
            (Scheme.Hom.resLE_comp_ι sqSpec basicOpen_X_le_preimage)) ⟨y, hy⟩
        exact ⟨g.base ⟨y, hy⟩, hyW, hgy⟩
      · rintro ⟨⟨q, hq⟩, hqW, hpq⟩
        have hp : p ∈ UX := by rw [hUX]; change sqSpec.base p ∈ UX; rw [← hpq]; exact hq
        refine ⟨⟨p, hp⟩, ?_, rfl⟩
        change g.base ⟨p, hp⟩ ∈ W
        have hgp : (g.base ⟨p, hp⟩).1 = q :=
          (congrFun (congrArg (fun k : (UX : Scheme.{0}) ⟶ A1 => (k.base : UX → A1))
            (Scheme.Hom.resLE_comp_ι sqSpec basicOpen_X_le_preimage)) ⟨p, hp⟩).trans hpq.symm
        rwa [show g.base ⟨p, hp⟩ = ⟨q, hq⟩ from Subtype.ext hgp]
    have hcomm : UX.ι.app Ω ≫ (UX : Scheme.{0}).presheaf.map (eqToHom hWpre.symm).op ≫ g.app W =
        sqSpec.app Ω ≫ A1.presheaf.map (eqToHom hΩpre).op ≫
          UX.ι.app (UX.ι ''ᵁ (g ⁻¹ᵁ W)) ≫
          (UX : Scheme.{0}).presheaf.map (eqToHom (preim_img (g ⁻¹ᵁ W)).symm).op := by
      have hres := Scheme.Hom.congr_app (Scheme.Hom.resLE_comp_ι sqSpec basicOpen_X_le_preimage) Ω
      simp only [Scheme.Hom.comp_app] at hres
      rw [g.naturality, ← Category.assoc,
        show UX.ι.app Ω ≫ g.app (UX.ι ⁻¹ᵁ Ω) =
          (sqSpec.app Ω ≫ UX.ι.app (sqSpec ⁻¹ᵁ Ω)) ≫ (UX : Scheme.{0}).presheaf.map (eqToHom _).op
          from hres]
      have hnat := UX.ι.naturality (eqToHom hΩpre).op
      simp only [Category.assoc]
      rw [reassoc_of% hnat, ← Functor.map_comp, ← Functor.map_comp]
      refine congrArg (fun k => sqSpec.app Ω ≫ UX.ι.app (sqSpec ⁻¹ᵁ Ω) ≫ k) ?_
      exact congrArg (UX : Scheme.{0}).presheaf.map (Subsingleton.elim _ _)
    have _ : IsIso (UX.ι.app Ω) := inferInstance
    have _ : IsIso (UX.ι.app (UX.ι ''ᵁ (g ⁻¹ᵁ W))) := inferInstance
    let iL : Γ(A1, Ω) ≅ Γ((UX : Scheme.{0}), W) :=
      asIso (UX.ι.app Ω) ≪≫ (UX : Scheme.{0}).presheaf.mapIso (eqToIso hWpre.symm).op
    let iR : Γ(A1, sqSpec ⁻¹ᵁ Ω) ≅ Γ((UX : Scheme.{0}), g ⁻¹ᵁ W) :=
      A1.presheaf.mapIso (eqToIso hΩpre).op ≪≫ asIso (UX.ι.app (UX.ι ''ᵁ (g ⁻¹ᵁ W))) ≪≫
        (UX : Scheme.{0}).presheaf.mapIso (eqToIso (preim_img (g ⁻¹ᵁ W)).symm).op
    have hsq : sqSpec.app Ω (iL.inv.hom a) = sqSpec.app Ω (iL.inv.hom b) := by
      have hiR : Function.Injective iR.hom.hom := fun u v huv => by
        simpa only [← CommRingCat.comp_apply, iR.hom_inv_id, CommRingCat.id_apply] using
          congrArg iR.inv.hom huv
      apply hiR
      have hca := (ConcreteCategory.congr_hom hcomm (iL.inv.hom a)).symm
      have hcb := (ConcreteCategory.congr_hom hcomm (iL.inv.hom b)).symm
      change iR.hom.hom _ = (g.app W).hom ((iL.inv ≫ iL.hom).hom a) at hca
      change iR.hom.hom _ = (g.app W).hom ((iL.inv ≫ iL.hom).hom b) at hcb
      rw [iL.inv_hom_id, CommRingCat.id_apply] at hca hcb
      exact hca.trans (hab.trans hcb.symm)
    have heqab : iL.inv.hom a = iL.inv.hom b := sqSpec_app_injective Ω hsq
    simpa only [← CommRingCat.comp_apply, iL.inv_hom_id, CommRingCat.id_apply] using
      congrArg iL.hom.hom heqab
  apply hg_inj
  let g0 := sqSpec.resLE basicOpenX basicOpenX basicOpen_X_le_preimage
  have hle1 : g0 ⁻¹ᵁ f2 ⁻¹ᵁ V ≤ (g0 ≫ f1) ⁻¹ᵁ V := by
    change g0 ⁻¹ᵁ f2 ⁻¹ᵁ V ≤ g0 ⁻¹ᵁ f1 ⁻¹ᵁ V; rw [hb]
  have hgoal : f1.app V ≫ (basicOpenX : Scheme.{0}).presheaf.map (eqToHom (by rw [hb])).op ≫
        g0.app (f2 ⁻¹ᵁ V) = f2.app V ≫ g0.app (f2 ⁻¹ᵁ V) := by
    have hc : ∀ {k1 k2 : (basicOpenX : Scheme.{0}) ⟶ Z} (h : k1 = k2)
        (e : g0 ⁻¹ᵁ f2 ⁻¹ᵁ V ≤ k1 ⁻¹ᵁ V),
        k1.appLE V _ e = k2.appLE V _ (h ▸ e) := by rintro _ _ rfl _; rfl
    have h1 := hc heq hle1
    have hcomp1 : f1.app V ≫ (basicOpenX : Scheme.{0}).presheaf.map (eqToHom (by rw [hb])).op ≫
        g0.app (f2 ⁻¹ᵁ V) = (g0 ≫ f1).appLE V (g0 ⁻¹ᵁ f2 ⁻¹ᵁ V) hle1 := by
      rw [g0.naturality, Scheme.Hom.comp_appLE]
      change f1.app V ≫ g0.app (f1 ⁻¹ᵁ V) ≫ (basicOpenX : Scheme.{0}).presheaf.map _ =
        (f1.app V ≫ (basicOpenX : Scheme.{0}).presheaf.map (homOfLE (le_refl _)).op) ≫
          g0.app (f1 ⁻¹ᵁ V) ≫ (basicOpenX : Scheme.{0}).presheaf.map _
      rw [show (homOfLE (le_refl (f1 ⁻¹ᵁ V))).op = 𝟙 _ from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_id, Category.comp_id]
      exact congrArg (fun k => f1.app V ≫ g0.app (f1 ⁻¹ᵁ V) ≫
        (basicOpenX : Scheme.{0}).presheaf.map k) (Subsingleton.elim _ _)
    have hcomp2 : f2.app V ≫ g0.app (f2 ⁻¹ᵁ V) =
        (g0 ≫ f2).appLE V (g0 ⁻¹ᵁ f2 ⁻¹ᵁ V) (heq ▸ hle1) := by
      rw [Scheme.Hom.comp_appLE]
      change f2.app V ≫ g0.app (f2 ⁻¹ᵁ V) =
        (f2.app V ≫ (basicOpenX : Scheme.{0}).presheaf.map (homOfLE (le_refl _)).op) ≫
          g0.app (f2 ⁻¹ᵁ V) ≫ (basicOpenX : Scheme.{0}).presheaf.map _
      rw [show (homOfLE (le_refl (f2 ⁻¹ᵁ V))).op = 𝟙 _ from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_id, Category.comp_id]
      refine congrArg (f2.app V ≫ ·) ((Category.comp_id _).symm.trans
        (congrArg (g0.app (f2 ⁻¹ᵁ V) ≫ ·) ?_))
      rw [← CategoryTheory.Functor.map_id (basicOpenX : Scheme.{0}).presheaf]
      exact congrArg (basicOpenX : Scheme.{0}).presheaf.map (Subsingleton.elim _ _)
    exact hcomp1.trans (h1.trans hcomp2.symm)
  exact ConcreteCategory.congr_hom hgoal r

/-! ### Section 3: Nullstellensatz and dual-number obstruction for étale `ℂ[X]`-algebras -/

private lemma exists_algHom_C_of_ne_top {A : Type} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (I : Ideal A) (hI : I ≠ ⊤) :
    ∃ ev : A →ₐ[ℂ] ℂ, ∀ a ∈ I, ev a = 0 := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  let π : MvPolynomial s ℂ →ₐ[ℂ] A := MvPolynomial.aeval (fun x : s => (x : A))
  have hπ : Function.Surjective π := by
    intro a
    have ha : a ∈ Algebra.adjoin ℂ (s : Set A) := hs.symm ▸ Algebra.mem_top
    rw [show (s : Set A) = Set.range (fun x : s => (x : A)) from Subtype.range_coe.symm,
      ← MvPolynomial.aeval_range] at ha
    exact ha
  let J : Ideal (MvPolynomial s ℂ) := Ideal.comap π.toRingHom I
  have hJ : J ≠ ⊤ := fun htop => hI ((Ideal.eq_top_iff_one I).mpr
    (by simpa [J, map_one] using (Ideal.eq_top_iff_one J).mp htop))
  have hne : (MvPolynomial.zeroLocus ℂ J).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hrad : MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ J) = J.radical :=
      MvPolynomial.vanishingIdeal_zeroLocus_eq_radical J
    rw [hemp] at hrad
    have h1 : (1 : MvPolynomial s ℂ) ∈ J.radical := by
      rw [← hrad]
      intro x hx
      exact False.elim hx
    obtain ⟨k, hk⟩ := h1
    rw [one_pow] at hk
    exact hJ ((Ideal.eq_top_iff_one J).mpr hk)
  obtain ⟨v, hv⟩ := hne
  let evP : MvPolynomial s ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval v
  have hker : RingHom.ker π.toRingHom ≤ RingHom.ker evP.toRingHom := fun p hp =>
    (MvPolynomial.mem_zeroLocus_iff.mp hv) p
      (show p ∈ J from show π p ∈ I by rw [show π p = 0 from hp]; exact I.zero_mem)
  let evR : A →+* ℂ := (Ideal.Quotient.lift (RingHom.ker π.toRingHom) evP.toRingHom hker).comp
    (RingHom.quotientKerEquivOfSurjective hπ).symm.toRingHom
  have hevπ : ∀ p : MvPolynomial s ℂ, evR (π p) = evP p := fun p => by
    change Ideal.Quotient.lift (RingHom.ker π.toRingHom) evP.toRingHom hker
      ((RingHom.quotientKerEquivOfSurjective hπ).symm (π p)) = evP p
    have hsymm : (RingHom.quotientKerEquivOfSurjective hπ).symm (π p) =
        Ideal.Quotient.mk (RingHom.ker π.toRingHom) p :=
      (RingHom.quotientKerEquivOfSurjective hπ).injective
        ((RingHom.quotientKerEquivOfSurjective hπ).apply_symm_apply (π p))
    rw [hsymm]
    rfl
  refine ⟨AlgHom.ofLinearMap
    { toFun := evR
      map_add' := evR.map_add
      map_smul' := fun c a => by
        rw [Algebra.smul_def, map_mul, ← π.commutes c, hevπ, evP.commutes]; rfl }
    evR.map_one evR.map_mul, fun a ha => ?_⟩
  obtain ⟨p, rfl⟩ := hπ a
  exact (hevπ p).trans ((MvPolynomial.mem_zeroLocus_iff.mp hv) p ha)

private noncomputable def dualIdeal : Ideal ℂ[X] := Ideal.span ({X ^ 2} : Set ℂ[X])

private noncomputable abbrev DualC : Type := ℂ[X] ⧸ dualIdeal

private noncomputable def dualEps : DualC := Ideal.Quotient.mk dualIdeal X

private lemma dualEps_sq : dualEps * dualEps = 0 := by
  rw [dualEps, ← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

private noncomputable def dualFst : DualC →+* ℂ :=
  Ideal.Quotient.lift dualIdeal (Polynomial.evalRingHom 0) fun p hp => by
    rw [dualIdeal, Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    simp

private lemma dualFst_algebraMap (z : ℂ) : dualFst (algebraMap ℂ DualC z) = z := by
  change (C z).eval 0 = z
  simp

private lemma dualFst_eps : dualFst dualEps = 0 := by
  change (X : ℂ[X]).eval 0 = 0
  simp

private lemma no_sq_eq_dualEps (α : DualC) : α * α ≠ dualEps := by
  intro h
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective α
  have h0 : p.coeff 0 = 0 := by
    have hf := congrArg dualFst h
    rw [map_mul, dualFst_eps, mul_self_eq_zero] at hf
    change p.eval 0 = 0 at hf
    rwa [coeff_zero_eq_eval_zero]
  rw [dualEps, ← map_mul, Ideal.Quotient.eq, dualIdeal, Ideal.mem_span_singleton] at h
  obtain ⟨q, hq⟩ := h
  have hc1 := congrArg (fun f : ℂ[X] => f.coeff 1) hq
  rw [coeff_sub, mul_coeff_one, coeff_X_one, coeff_X_pow_mul'] at hc1
  simp [h0] at hc1

private lemma exists_etale_dual_lift {A : Type} [CommRing A] (φ : ℂ[X] →+* A)
    (hφ : φ.Etale) (hnt : Nontrivial A) {r : ℝ} (hr : 0 < r) :
    ∃ (c : ℂ) (τ : A →+* DualC), ‖c‖ < r ∧
      τ.comp (φ.comp Polynomial.C) = algebraMap ℂ DualC ∧
      τ (φ X) = algebraMap ℂ DualC c + dualEps := by
  let _ : Algebra ℂ[X] A := φ.toAlgebra
  let _ : Algebra ℂ A := (φ.comp Polynomial.C).toAlgebra
  have _ : IsScalarTower ℂ ℂ[X] A := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have _ : Algebra.Etale ℂ[X] A := hφ.toAlgebra
  have hopen : IsOpenMap (PrimeSpectrum.comap φ) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := ℂ[X]) (S := A)
  have hrange_open : IsOpen (Set.range (PrimeSpectrum.comap φ)) := by
    rw [← Set.image_univ]
    exact hopen _ isOpen_univ
  obtain ⟨p0⟩ : Nonempty (PrimeSpectrum A) := PrimeSpectrum.nonempty_iff_nontrivial.mpr hnt
  obtain ⟨_, ⟨P, rfl⟩, hp0P, hPrange⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens
      (show PrimeSpectrum.comap φ p0 ∈ (⟨_, hrange_open⟩ : TopologicalSpace.Opens _) from
        ⟨p0, rfl⟩)
  have hPne : P ≠ 0 := fun h0 => by simp [h0] at hp0P
  let seq : ℕ → ℂ := fun n => ((r / (n + 2 : ℝ) : ℝ) : ℂ)
  have hseq_inj : Function.Injective seq := fun m n hmn => by
    have hre : r / (m + 2 : ℝ) = r / (n + 2 : ℝ) := Complex.ofReal_injective hmn
    have hm2 : (0 : ℝ) < m + 2 := by positivity
    have hn2 : (0 : ℝ) < n + 2 := by positivity
    have := (div_eq_div_iff hm2.ne' hn2.ne').mp hre
    have hmnR : (m : ℝ) = n := by nlinarith
    exact_mod_cast hmnR
  have hex_n : ∃ n : ℕ, seq n ∉ P.roots.toFinset := by
    by_contra hall
    have hall' : ∀ n : ℕ, seq n ∈ P.roots.toFinset := fun n =>
      Classical.not_not.mp fun h => hall ⟨n, h⟩
    have hsub : Finset.image seq (Finset.range (P.roots.toFinset.card + 1)) ⊆ P.roots.toFinset :=
      fun _ hx => let ⟨n, _, hn⟩ := Finset.mem_image.mp hx; hn ▸ hall' n
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hseq_inj, Finset.card_range] at hcard
    omega
  obtain ⟨n, hn⟩ := hex_n
  let c : ℂ := seq n
  have hcr : ‖c‖ < r := by
    have hpos : 0 < r / (n + 2 : ℝ) := by positivity
    rw [show c = ((r / (n + 2 : ℝ) : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
    exact div_lt_self hr (by linarith)
  have hPc : P.eval c ≠ 0 := fun h0 => hn (Multiset.mem_toFinset.mpr ((mem_roots hPne).mpr h0))
  obtain ⟨qA, hqA⟩ := hPrange (show maxPtC c ∈ PrimeSpectrum.basicOpen P from
    fun h => hPc ((mem_maxPtC_iff c P).mp h))
  have hIne : Ideal.map φ (Ideal.span {X - C c}) ≠ ⊤ := fun htop =>
    qA.isPrime.ne_top (eq_top_iff.mpr (htop ▸ Ideal.map_le_iff_le_comap.mpr
      (congrArg PrimeSpectrum.asIdeal hqA).ge))
  have _ : Algebra.FiniteType ℂ A :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ ℂ[X]) inferInstance
  obtain ⟨ev, hev⟩ := exists_algHom_C_of_ne_top (Ideal.map φ (Ideal.span {X - C c})) hIne
  have hevX : ev (φ X) = c := by
    have h0 : ev (φ (X - C c)) = 0 := hev _ (Ideal.mem_map_of_mem φ (Ideal.subset_span rfl))
    rw [map_sub, map_sub, show ev (φ (C c)) = c from ev.commutes c] at h0
    exact sub_eq_zero.mp h0
  let pToD : ℂ[X] →+* DualC :=
    Polynomial.eval₂RingHom (algebraMap ℂ DualC) (algebraMap ℂ DualC c + dualEps)
  let _ : Algebra ℂ[X] DualC := pToD.toAlgebra
  let epsIdeal : Ideal DualC := Ideal.span {dualEps}
  have heps2 : epsIdeal ^ 2 = ⊥ := by
    rw [pow_two, Ideal.span_singleton_mul_span_singleton, dualEps_sq, Ideal.span_singleton_zero]
  let qToC : DualC ⧸ epsIdeal →+* ℂ :=
    Ideal.Quotient.lift epsIdeal dualFst fun d hd => by
      rw [Ideal.mem_span_singleton] at hd
      obtain ⟨u, rfl⟩ := hd
      simp [dualFst_eps]
  have hqToC_bij : Function.Bijective qToC := by
    refine ⟨fun x y hxy => ?_, fun z =>
      ⟨Ideal.Quotient.mk epsIdeal (algebraMap ℂ DualC z), dualFst_algebraMap z⟩⟩
    obtain ⟨dx, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨dy, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨px, rfl⟩ := Ideal.Quotient.mk_surjective dx
    obtain ⟨py, rfl⟩ := Ideal.Quotient.mk_surjective dy
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have h0 : (px - py).IsRoot 0 := by
      have : px.eval 0 = py.eval 0 := hxy
      change (px - py).eval 0 = 0
      simp [this]
    obtain ⟨u, hu⟩ := dvd_iff_isRoot.mpr h0
    rw [C_0, sub_zero] at hu
    exact ⟨Ideal.Quotient.mk dualIdeal u, by rw [← map_sub, hu, map_mul]; rfl⟩
  let cToQ : ℂ →+* DualC ⧸ epsIdeal := (RingEquiv.ofBijective qToC hqToC_bij).symm.toRingHom
  have hqC : ∀ z : ℂ, qToC (cToQ z) = z := (RingEquiv.ofBijective qToC hqToC_bij).apply_symm_apply
  let evQ : A →ₐ[ℂ[X]] DualC ⧸ epsIdeal :=
    { toRingHom := cToQ.comp ev.toRingHom
      commutes' := fun p => by
        apply hqToC_bij.1
        change qToC (cToQ (ev (φ p))) = qToC (Ideal.Quotient.mk epsIdeal (pToD p))
        rw [hqC]
        change ev (φ p) = dualFst (pToD p)
        have hcomp1 : ev.toRingHom.comp φ = Polynomial.evalRingHom c :=
          Polynomial.ringHom_ext
            (fun z => show ev (φ (C z)) = (C z).eval c by
              rw [eval_C, show φ (C z) = algebraMap ℂ A z from rfl]
              exact ev.commutes z)
            (show ev (φ X) = X.eval c by rw [eval_X]; exact hevX)
        have hcomp2 : dualFst.comp pToD = Polynomial.evalRingHom c :=
          Polynomial.ringHom_ext (fun z => by
            simp [pToD, dualFst_algebraMap])
            (by simp [pToD, dualFst_algebraMap, dualFst_eps])
        exact (RingHom.congr_fun hcomp1 p).trans (RingHom.congr_fun hcomp2 p).symm }
  obtain ⟨τ, _⟩ := (Algebra.FormallyEtale.comp_bijective ℂ[X] A epsIdeal heps2).2 evQ
  refine ⟨c, τ.toRingHom, hcr, ?_, ?_⟩
  · ext z
    have hz : τ (φ (C z)) = pToD (C z) := τ.commutes (C z)
    simpa [pToD] using hz
  · have hX : τ (φ X) = pToD X := τ.commutes X
    simpa [pToD] using hX

/-! ### Section 4: `ℙ¹_ℂ`, its affine charts, `ℤ/2ℤ`-quotient `π`, and translation family `g_c` -/

open OMA.S_mo_429231

private lemma glueTwo {S Z W0 W1 W01 : Scheme.{0}}
    (V0 V1 : S.Opens) (hcov : V0 ⊔ V1 = ⊤)
    (j0 : W0 ⟶ S) (j1 : W1 ⟶ S) [IsOpenImmersion j0] [IsOpenImmersion j1]
    (hj0 : Set.range j0.base = (V0 : Set S)) (hj1 : Set.range j1.base = (V1 : Set S))
    (j01 : W01 ⟶ W0) (k01 : W01 ⟶ W1) [IsOpenImmersion j01]
    (hjk : j01 ≫ j0 = k01 ≫ j1)
    (hr01 : Set.range (j01 ≫ j0).base = ((V0 ⊓ V1 : S.Opens) : Set S))
    (f0 : W0 ⟶ Z) (f1 : W1 ⟶ Z) (h01 : j01 ≫ f0 = k01 ≫ f1) :
    ∃! f : S ⟶ Z, j0 ≫ f = f0 ∧ j1 ≫ f = f1 := by
  let e0 : (V0 : Scheme.{0}) ≅ W0 := IsOpenImmersion.isoOfRangeEq V0.ι j0 (by simp [hj0])
  have he0 : e0.hom ≫ j0 = V0.ι := IsOpenImmersion.isoOfRangeEq_hom_fac V0.ι j0 _
  have he0' : e0.inv ≫ V0.ι = j0 := IsOpenImmersion.isoOfRangeEq_inv_fac V0.ι j0 _
  let e1 : (V1 : Scheme.{0}) ≅ W1 := IsOpenImmersion.isoOfRangeEq V1.ι j1 (by simp [hj1])
  have he1 : e1.hom ≫ j1 = V1.ι := IsOpenImmersion.isoOfRangeEq_hom_fac V1.ι j1 _
  have he1' : e1.inv ≫ V1.ι = j1 := IsOpenImmersion.isoOfRangeEq_inv_fac V1.ι j1 _
  let fam : Bool → S.Opens := fun b => bif b then V1 else V0
  have hsup : (⨆ b : Bool, fam b) = ⊤ := by
    rw [← hcov]
    refine le_antisymm (iSup_le fun b => by cases b <;> simp [fam])
      (sup_le (le_iSup fam false) (le_iSup fam true))
  let 𝒰 := Scheme.Opens.iSupOpenCover fam
  let g : ∀ b : Bool, 𝒰.X b ⟶ Z := fun b =>
    match b with
    | false => e0.hom ≫ f0
    | true => e1.hom ≫ f1
  have h01_pb : Limits.pullback.fst (𝒰.f false) (𝒰.f true) ≫ e0.hom ≫ f0 =
      Limits.pullback.snd (𝒰.f false) (𝒰.f true) ≫ e1.hom ≫ f1 := by
    let p : Limits.pullback (𝒰.f false) (𝒰.f true) ⟶ S :=
      Limits.pullback.fst (𝒰.f false) (𝒰.f true) ≫ V0.ι
    have hp_eq : p = Limits.pullback.snd (𝒰.f false) (𝒰.f true) ≫ V1.ι := by
      have hc := congrArg (· ≫ (⨆ b, fam b).ι)
        (Limits.pullback.condition (f := 𝒰.f false) (g := 𝒰.f true))
      have h0i : 𝒰.f false ≫ (⨆ b, fam b).ι = V0.ι := Scheme.homOfLE_ι S (le_iSup fam false)
      have h1i : 𝒰.f true ≫ (⨆ b, fam b).ι = V1.ι := Scheme.homOfLE_ι S (le_iSup fam true)
      rwa [Category.assoc, Category.assoc, h0i, h1i] at hc
    have hpr : Set.range p.base ⊆ Set.range (j01 ≫ j0).base := by
      rw [hr01]
      rintro _ ⟨w, rfl⟩
      have h0 : p.base w ∈ (V0 : Set S) :=
        ((Limits.pullback.fst (𝒰.f false) (𝒰.f true)).base w).2
      have h1 : p.base w ∈ (V1 : Set S) := by
        have hw := congrFun (congrArg (fun q : _ ⟶ S => (q.base : _ → S)) hp_eq) w
        change p.base w ∈ (V1 : Set S)
        rw [hw]
        exact ((Limits.pullback.snd (𝒰.f false) (𝒰.f true)).base w).2
      exact ⟨h0, h1⟩
    let ℓ := IsOpenImmersion.lift (j01 ≫ j0) p hpr
    have hℓ : ℓ ≫ j01 ≫ j0 = p := IsOpenImmersion.lift_fac (j01 ≫ j0) p hpr
    have hℓ0 : ℓ ≫ j01 = Limits.pullback.fst (𝒰.f false) (𝒰.f true) ≫ e0.hom := by
      apply (cancel_mono j0).mp
      exact (Category.assoc ℓ j01 j0).trans (hℓ.trans
        ((congrArg (Limits.pullback.fst (𝒰.f false) (𝒰.f true) ≫ ·) he0.symm).trans
          (Category.assoc _ e0.hom j0).symm))
    have hℓ1 : ℓ ≫ k01 = Limits.pullback.snd (𝒰.f false) (𝒰.f true) ≫ e1.hom := by
      apply (cancel_mono j1).mp
      exact (Category.assoc ℓ k01 j1).trans ((congrArg (ℓ ≫ ·) hjk.symm).trans
        ((hℓ.trans hp_eq).trans
          ((congrArg (Limits.pullback.snd (𝒰.f false) (𝒰.f true) ≫ ·) he1.symm).trans
            (Category.assoc _ e1.hom j1).symm)))
    exact (Category.assoc _ e0.hom f0).symm.trans
      ((congrArg (· ≫ f0) hℓ0.symm).trans
        ((Category.assoc ℓ j01 f0).trans
          ((congrArg (ℓ ≫ ·) h01).trans
            ((Category.assoc ℓ k01 f1).symm.trans
              ((congrArg (· ≫ f1) hℓ1).trans (Category.assoc _ e1.hom f1))))))
  have hg : ∀ b1 b2 : Bool,
      Limits.pullback.fst (𝒰.f b1) (𝒰.f b2) ≫ g b1 =
        Limits.pullback.snd (𝒰.f b1) (𝒰.f b2) ≫ g b2 := by
    intro b1 b2
    cases b1 <;> cases b2
    · have _ : Mono (𝒰.f false) := by
        change Mono (S.homOfLE (le_iSup fam false)); infer_instance
      have heq : Limits.pullback.fst (𝒰.f false) (𝒰.f false) =
          Limits.pullback.snd (𝒰.f false) (𝒰.f false) := by
        rw [← cancel_mono (𝒰.f false), Limits.pullback.condition]
      rw [heq]
    · exact h01_pb
    · let sym := Limits.pullbackSymmetry (𝒰.f true) (𝒰.f false)
      rw [← cancel_epi sym.inv, Limits.pullbackSymmetry_inv_comp_fst_assoc,
        Limits.pullbackSymmetry_inv_comp_snd_assoc]
      exact h01_pb.symm
    · have _ : Mono (𝒰.f true) := by
        change Mono (S.homOfLE (le_iSup fam true)); infer_instance
      have heq : Limits.pullback.fst (𝒰.f true) (𝒰.f true) =
          Limits.pullback.snd (𝒰.f true) (𝒰.f true) := by
        rw [← cancel_mono (𝒰.f true), Limits.pullback.condition]
      rw [heq]
  let fSup : ((⨆ b, fam b : S.Opens) : Scheme.{0}) ⟶ Z := 𝒰.glueMorphisms g hg
  let topToSup : S ⟶ ((⨆ b, fam b : S.Opens) : Scheme.{0}) :=
    S.topIso.inv ≫ S.homOfLE hsup.ge
  have htop_ι : topToSup ≫ (⨆ b, fam b).ι = 𝟙 S := by
    dsimp only [topToSup]
    rw [Category.assoc, Scheme.homOfLE_ι, ← Scheme.topIso_hom, Iso.inv_hom_id]
  have hι_top : ∀ b : Bool, (fam b).ι ≫ topToSup = 𝒰.f b := by
    intro b
    apply (cancel_mono (⨆ c, fam c).ι).mp
    rw [Category.assoc, htop_ι, Category.comp_id]
    exact (Scheme.homOfLE_ι S (le_iSup fam b)).symm
  let f : S ⟶ Z := topToSup ≫ fSup
  have hf0 : j0 ≫ f = f0 := by
    have h1 : V0.ι ≫ topToSup = 𝒰.f false := hι_top false
    have h2 : 𝒰.f false ≫ fSup = e0.hom ≫ f0 := 𝒰.ι_glueMorphisms g hg false
    rw [← he0', Category.assoc]
    exact congrArg (e0.inv ≫ ·) ((Category.assoc V0.ι topToSup fSup).symm.trans
      ((congrArg (· ≫ fSup) h1).trans h2)) |>.trans (e0.inv_hom_id_assoc f0)
  have hf1 : j1 ≫ f = f1 := by
    have h1 : V1.ι ≫ topToSup = 𝒰.f true := hι_top true
    have h2 : 𝒰.f true ≫ fSup = e1.hom ≫ f1 := 𝒰.ι_glueMorphisms g hg true
    rw [← he1', Category.assoc]
    exact congrArg (e1.inv ≫ ·) ((Category.assoc V1.ι topToSup fSup).symm.trans
      ((congrArg (· ≫ fSup) h1).trans h2)) |>.trans (e1.inv_hom_id_assoc f1)
  refine ⟨f, ⟨hf0, hf1⟩, fun f' ⟨hf0', hf1'⟩ => ?_⟩
  have _ : IsIso (⨆ b, fam b).ι :=
    ⟨topToSup, by rw [← cancel_mono (⨆ b, fam b).ι, Category.assoc, htop_ι,
      Category.comp_id, Category.id_comp], htop_ι⟩
  rw [← cancel_epi (⨆ b, fam b).ι]
  apply 𝒰.hom_ext
  intro b
  have hfb : 𝒰.f b ≫ (⨆ c, fam c).ι = (fam b).ι := Scheme.homOfLE_ι S (le_iSup fam b)
  rw [← Category.assoc, hfb, ← Category.assoc, hfb]
  cases b
  · change V0.ι ≫ f' = V0.ι ≫ f
    rw [← he0, Category.assoc, hf0', Category.assoc, hf0]
  · change V1.ι ≫ f' = V1.ι ≫ f
    rw [← he1, Category.assoc, hf1', Category.assoc, hf1]

private noncomputable abbrev S2 : Type := MvPolynomial (Fin (1 + 1)) ℂ

private noncomputable abbrev grS2 : ℕ → Submodule ℂ S2 :=
  MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℂ

private noncomputable local instance instGradedS2 : GradedRing grS2 :=
  MvPolynomial.gradedAlgebra

private noncomputable abbrev P1 : Scheme.{0} := projSpace 1

private noncomputable abbrev p1 : P1 ⟶ specC := projSpaceToSpecC 1

private noncomputable def x0 : S2 := MvPolynomial.X 0

private noncomputable def x1 : S2 := MvPolynomial.X 1

private noncomputable def x01 : S2 := x0 * x1

private lemma hx0 : x0 ∈ grS2 1 := MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)

private lemma hx1 : x1 ∈ grS2 1 := MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)

private lemma hx01 : x01 ∈ grS2 2 :=
  show (x0 * x1).IsHomogeneous (1 + 1) from hx0.mul hx1

private noncomputable def U0 : P1.Opens := Proj.basicOpen grS2 x0

private noncomputable def U1 : P1.Opens := Proj.basicOpen grS2 x1

private lemma U0_sup_U1 : U0 ⊔ U1 = ⊤ := by
  refine top_le_iff.mp fun q _ => ?_
  by_contra hq
  have hq0 : x0 ∈ q.asHomogeneousIdeal := by
    by_contra h0; exact hq (Or.inl h0)
  have hq1 : x1 ∈ q.asHomogeneousIdeal := by
    by_contra h1; exact hq (Or.inr h1)
  let _ : GradedRing grS2 := MvPolynomial.gradedAlgebra
  refine q.not_irrelevant_le fun f hf => ?_
  have hf0 : (DirectSum.decompose grS2 f 0 : S2) = 0 := hf
  have hsum : f = ∑ i ∈ (DirectSum.decompose grS2 f).support, (DirectSum.decompose grS2 f i : S2) :=
    (DirectSum.sum_support_decompose grS2 f).symm
  rw [hsum]
  refine Ideal.sum_mem q.asHomogeneousIdeal.toIdeal fun d _ => ?_
  by_cases hd0 : d = 0
  · subst hd0; rw [hf0]; exact q.asHomogeneousIdeal.toIdeal.zero_mem
  · let g : S2 := (DirectSum.decompose grS2 f d : S2)
    have hg : g.IsHomogeneous d := (DirectSum.decompose grS2 f d).2
    change g ∈ q.asHomogeneousIdeal.toIdeal
    rw [g.as_sum]
    refine Ideal.sum_mem q.asHomogeneousIdeal.toIdeal fun e he => ?_
    have hdeg : ∑ i : Fin 2, e i = d := by
      have hc : g.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      have hw := hg hc
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
    have hex : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
      rw [Fin.sum_univ_two] at hdeg
      omega
    rcases hex with h0 | h1
    · have hdvd : x0 ∣ MvPolynomial.monomial e (g.coeff e) := by
        refine ⟨MvPolynomial.monomial (e - Finsupp.single 0 1) (g.coeff e), ?_⟩
        rw [x0, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        refine congrArg (MvPolynomial.monomial · (g.coeff e)) (Finsupp.ext fun i => ?_)
        by_cases hi : i = 0
        · subst hi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · have hne : (0 : Fin (1 + 1)) ≠ i := Ne.symm hi
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, if_neg hne,
            zero_add, Nat.sub_zero]
      obtain ⟨u, hu⟩ := hdvd
      rw [hu]; exact Ideal.mul_mem_right u q.asHomogeneousIdeal.toIdeal hq0
    · have hdvd : x1 ∣ MvPolynomial.monomial e (g.coeff e) := by
        refine ⟨MvPolynomial.monomial (e - Finsupp.single 1 1) (g.coeff e), ?_⟩
        rw [x1, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        refine congrArg (MvPolynomial.monomial · (g.coeff e)) (Finsupp.ext fun i => ?_)
        by_cases hi : i = 1
        · subst hi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · have hne : (1 : Fin (1 + 1)) ≠ i := Ne.symm hi
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, if_neg hne,
            zero_add, Nat.sub_zero]
      obtain ⟨u, hu⟩ := hdvd
      rw [hu]; exact Ideal.mul_mem_right u q.asHomogeneousIdeal.toIdeal hq1

private noncomputable def hlValHom (f : S2) :
    HomogeneousLocalization.Away grS2 f →+* Localization.Away f where
  toFun z := z.val
  map_one' := HomogeneousLocalization.val_one
  map_zero' := HomogeneousLocalization.val_zero
  map_add' _ _ := HomogeneousLocalization.val_add _ _
  map_mul' _ _ := HomogeneousLocalization.val_mul _ _

private lemma loc_mk_sum {f : S2} {ι : Type} (s : Finset ι) (a : ι → S2)
    (d : Submonoid.powers f) :
    Localization.mk (∑ i ∈ s, a i) d = ∑ i ∈ s, Localization.mk (a i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Localization.mk_zero]
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt, Finset.sum_insert hjt, ← ih, Localization.add_mk_self]

private lemma fromZero_val (f : S2) (c : ℂ) :
    (HomogeneousLocalization.fromZeroRingHom grS2 (Submonoid.powers f)
      (algebraMap ℂ (grS2 0) c)).val =
      algebraMap S2 (Localization.Away f) (MvPolynomial.C c) := by
  change (HomogeneousLocalization.mk _).val = _
  rw [HomogeneousLocalization.val_mk, ← Localization.mk_one_eq_algebraMap]
  rfl

private lemma away_lift_eq {R S : Type} [CommRing R] [CommRing S] (x : R) (g : R →+* S)
    (hu : IsUnit (g x)) (r : R) :
    IsLocalization.Away.lift (S := Localization.Away x) x hu
      (algebraMap R (Localization.Away x) r) =
      g r :=
  IsLocalization.lift_eq (M := Submonoid.powers x) (S := Localization.Away x) _ r

private lemma away_lift_mk {R S : Type} [CommRing R] [CommRing S] (x : R) (g : R →+* S)
    (hu : IsUnit (g x)) (a : R) (s : Submonoid.powers x) (v : S) (hv : g a = v * g s.1) :
    IsLocalization.Away.lift (S := Localization.Away x) x hu (Localization.mk a s) = v := by
  rw [Localization.mk_eq_mk']
  exact (IsLocalization.lift_mk'_spec (M := Submonoid.powers x)
    (S := Localization.Away x) _ a v s).mpr (hv.trans (mul_comm v (g s.1)))

private lemma xvar_pow_ne_zero (i : Fin 2) (k : ℕ) : (MvPolynomial.X i : S2) ^ k ≠ 0 :=
  pow_ne_zero k (MvPolynomial.X_ne_zero i)

private noncomputable def awayChartEv (i : Fin 2) : S2 →+* ℂ[X] :=
  (MvPolynomial.aeval (fun r : Fin 2 => if r = i then (1 : ℂ[X]) else X)).toRingHom

private lemma awayChartEv_self (i : Fin 2) : awayChartEv i (MvPolynomial.X i) = 1 := by
  simp [awayChartEv]

private lemma awayChartEv_other (i j : Fin 2) (hij : i ≠ j) :
    awayChartEv i (MvPolynomial.X j) = X := by
  simp [awayChartEv, hij.symm]

private lemma awayChartEv_unit (i : Fin 2) : IsUnit (awayChartEv i (MvPolynomial.X i)) := by
  rw [awayChartEv_self]; exact isUnit_one

private noncomputable def awayChartFwd (i : Fin 2) :
    HomogeneousLocalization.Away grS2 (MvPolynomial.X i) →+* ℂ[X] :=
  let _ : GradedRing grS2 := MvPolynomial.gradedAlgebra
  let locLift : Localization.Away (MvPolynomial.X i : S2) →+* ℂ[X] :=
    IsLocalization.Away.lift (g := awayChartEv i) (MvPolynomial.X i) (awayChartEv_unit i)
  { toFun := fun z => locLift z.val
    map_one' := by rw [HomogeneousLocalization.val_one, map_one]
    map_zero' := by rw [HomogeneousLocalization.val_zero, map_zero]
    map_add' := fun a b => by rw [HomogeneousLocalization.val_add, map_add]
    map_mul' := fun a b => by rw [HomogeneousLocalization.val_mul, map_mul] }

private noncomputable def awayChartCHom (i : Fin 2) :
    ℂ →+* HomogeneousLocalization.Away grS2 (MvPolynomial.X i) :=
  let _ : GradedRing grS2 := MvPolynomial.gradedAlgebra
  (HomogeneousLocalization.fromZeroRingHom grS2
    (Submonoid.powers (MvPolynomial.X i : S2))).comp (algebraMap ℂ (grS2 0))

private noncomputable def awayChartTElt (i j : Fin 2) :
    HomogeneousLocalization.Away grS2 (MvPolynomial.X i) :=
  let _ : GradedRing grS2 := MvPolynomial.gradedAlgebra
  HomogeneousLocalization.Away.mk grS2 (MvPolynomial.isHomogeneous_X ℂ i) 1 (MvPolynomial.X j)
    (show (MvPolynomial.X j : S2).IsHomogeneous (1 • 1) by
      rw [one_smul]; exact MvPolynomial.isHomogeneous_X ℂ j)

private noncomputable def awayChartBwd (i j : Fin 2) :
    ℂ[X] →+* HomogeneousLocalization.Away grS2 (MvPolynomial.X i) :=
  Polynomial.eval₂RingHom (awayChartCHom i) (awayChartTElt i j)

private lemma awayChartTElt_val (i j : Fin 2) :
    (awayChartTElt i j).val =
      Localization.mk (MvPolynomial.X j : S2)
        (⟨(MvPolynomial.X i : S2), ⟨1, pow_one _⟩⟩ :
          Submonoid.powers (MvPolynomial.X i : S2)) := by
  let _ : GradedRing grS2 := MvPolynomial.gradedAlgebra
  dsimp only [awayChartTElt, HomogeneousLocalization.Away.mk]
  rw [HomogeneousLocalization.val_mk]
  exact congrArg (Localization.mk _) (Subtype.ext (pow_one _))

private lemma awayChartTElt_pow_val (i j : Fin 2) (m : ℕ) :
    (awayChartTElt i j ^ m).val =
      Localization.mk ((MvPolynomial.X j : S2) ^ m)
        (⟨(MvPolynomial.X i : S2) ^ m, ⟨m, rfl⟩⟩ :
          Submonoid.powers (MvPolynomial.X i : S2)) := by
  let _ : GradedRing grS2 := MvPolynomial.gradedAlgebra
  let xi : S2 := MvPolynomial.X i
  let xj : S2 := MvPolynomial.X j
  induction m with
  | zero =>
    rw [pow_zero, HomogeneousLocalization.val_one, ← Localization.mk_one]
    exact congrArg (Localization.mk 1) (Subtype.ext (pow_zero xi).symm)
  | succ m ih =>
    rw [pow_succ, HomogeneousLocalization.val_mul, ih, awayChartTElt_val i j, Localization.mk_mul]
    exact congrArg (Localization.mk (xj ^ m * xj)) (Subtype.ext (pow_succ xi m).symm)

private lemma awayChart_monomial_id (c : ℂ) (xi xj : S2) (a b : ℕ) :
    (1 : S2) * (MvPolynomial.C c * xj ^ b * (xi ^ a * xi ^ b)) =
      1 * (MvPolynomial.C c * xi ^ a * xj ^ b * (1 * xi ^ b)) := by
  ring

private lemma awayChart_bwd_fwd (i j : Fin 2) (hij : i ≠ j)
    (z : HomogeneousLocalization.Away grS2 (MvPolynomial.X i)) :
    awayChartBwd i j (awayChartFwd i z) = z := by
  let _ : GradedRing grS2 := MvPolynomial.gradedAlgebra
  let xi : S2 := MvPolynomial.X i
  let xj : S2 := MvPolynomial.X j
  have hxi : xi ∈ grS2 1 := MvPolynomial.isHomogeneous_X ℂ i
  induction z using Quotient.inductionOn' with
  | h nd =>
    rcases nd with ⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hdk⟩⟩
    dsimp only at hdk
    have hxk : (xi ^ k).IsHomogeneous k := by simpa using hxi.pow k
    have hden_ne : den ≠ 0 := hdk ▸ xvar_pow_ne_zero i k
    have hdk_deg : d = k := MvPolynomial.IsHomogeneous.inj_right hden (hdk ▸ hxk) hden_ne
    have hnum_k : num.IsHomogeneous k := hdk_deg ▸ hnum
    change awayChartBwd i j (awayChartFwd i (HomogeneousLocalization.mk _)) =
      HomogeneousLocalization.mk _
    rw [HomogeneousLocalization.ext_iff_val]
    have hfwd : awayChartFwd i
        (HomogeneousLocalization.mk ⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hdk⟩⟩) =
        awayChartEv i num := by
      change IsLocalization.Away.lift xi (awayChartEv_unit i)
        (HomogeneousLocalization.mk _).val = awayChartEv i num
      rw [HomogeneousLocalization.val_mk]
      exact away_lift_mk xi (awayChartEv i) (awayChartEv_unit i) num ⟨den, ⟨k, hdk⟩⟩
        (awayChartEv i num)
        (by dsimp only; rw [← hdk, map_pow, awayChartEv_self, one_pow, mul_one])
    have hrhs : (HomogeneousLocalization.mk ⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hdk⟩⟩ :
        HomogeneousLocalization.Away grS2 xi).val =
        Localization.mk num (⟨xi ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers xi) := by
      rw [HomogeneousLocalization.val_mk]
      exact congrArg (Localization.mk num) (Subtype.ext hdk.symm)
    rw [hfwd, hrhs]
    change hlValHom xi (awayChartBwd i j (awayChartEv i num)) = _
    conv_lhs => rw [num.as_sum]
    conv_rhs => rw [num.as_sum]
    rw [map_sum, map_sum, map_sum, loc_mk_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    change (awayChartBwd i j (awayChartEv i (MvPolynomial.monomial e (num.coeff e)))).val = _
    have hdeg : e i + e j = k := by
      have hc : num.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      have hw : ∑ r : Fin 2, e r = k := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hnum_k hc
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa [Fin.sum_univ_two] using hw
      · simpa [Fin.sum_univ_two, add_comm] using hw
      · exact absurd rfl hij
    have hmon : MvPolynomial.monomial e (num.coeff e) =
        MvPolynomial.C (num.coeff e) * xi ^ (e i) * xj ^ (e j) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change MvPolynomial.C (num.coeff e) * (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) =
          MvPolynomial.C (num.coeff e) * MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1
        ring
      · change MvPolynomial.C (num.coeff e) * (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) =
          MvPolynomial.C (num.coeff e) * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 0 ^ e 0
        ring
      · exact absurd rfl hij
    have hev_mon : awayChartEv i (MvPolynomial.monomial e (num.coeff e)) =
        C (num.coeff e) * X ^ (e j) := by
      rw [hmon, map_mul, map_mul, map_pow, map_pow, awayChartEv_self,
        awayChartEv_other i j hij, one_pow, mul_one]
      exact congrArg (· * X ^ e j) (MvPolynomial.aeval_C _ (num.coeff e))
    rw [hev_mon, map_mul, map_pow,
      show awayChartBwd i j (C (num.coeff e)) = awayChartCHom i (num.coeff e) from eval₂_C _ _,
      show awayChartBwd i j X = awayChartTElt i j from eval₂_X _ _,
      HomogeneousLocalization.val_mul,
      show (awayChartCHom i (num.coeff e)).val = _ from fromZero_val xi (num.coeff e),
      awayChartTElt_pow_val i j (e j), ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, hmon, ← hdeg, pow_add]
    exact (show xi ^ e i * xi ^ e j * (MvPolynomial.C (num.coeff e) * xj ^ e j) =
        xi ^ e j * (MvPolynomial.C (num.coeff e) * xi ^ e i * xj ^ e j) by ring)

private noncomputable def awayChartEquiv (i j : Fin 2) (hij : i ≠ j) :
    HomogeneousLocalization.Away grS2 (MvPolynomial.X i) ≃+* ℂ[X] := by
  let _ : GradedRing grS2 := MvPolynomial.gradedAlgebra
  let xi : S2 := MvPolynomial.X i
  let xj : S2 := MvPolynomial.X j
  refine RingEquiv.ofRingHom (awayChartFwd i) (awayChartBwd i j)
    (Polynomial.ringHom_ext (fun c => ?_) ?_)
    (RingHom.ext (awayChart_bwd_fwd i j hij))
  · change IsLocalization.Away.lift xi (awayChartEv_unit i) (awayChartBwd i j (C c)).val = C c
    rw [show awayChartBwd i j (C c) = awayChartCHom i c from eval₂_C _ _,
      show (awayChartCHom i c).val = _ from fromZero_val xi c,
      away_lift_eq xi (awayChartEv i) (awayChartEv_unit i)]
    exact MvPolynomial.aeval_C _ c
  · change IsLocalization.Away.lift xi (awayChartEv_unit i) (awayChartBwd i j X).val = X
    rw [show awayChartBwd i j X = awayChartTElt i j from eval₂_X _ _, awayChartTElt_val i j]
    exact away_lift_mk xi (awayChartEv i) (awayChartEv_unit i) xj _ X
      (by dsimp only; rw [awayChartEv_self, awayChartEv_other i j hij, mul_one])

private noncomputable def awayEquiv0 : HomogeneousLocalization.Away grS2 x0 ≃+* ℂ[X] :=
  awayChartEquiv 0 1 (by omega)

private noncomputable def awayEquiv1 : HomogeneousLocalization.Away grS2 x1 ≃+* ℂ[X] :=
  awayChartEquiv 1 0 (by omega)

private noncomputable def away0 : A1 ⟶ P1 :=
  Spec.map (CommRingCat.ofHom awayEquiv0.toRingHom) ≫ Proj.awayι grS2 x0 hx0 zero_lt_one

private noncomputable def away1 : A1 ⟶ P1 :=
  Spec.map (CommRingCat.ofHom awayEquiv1.toRingHom) ≫ Proj.awayι grS2 x1 hx1 zero_lt_one

private noncomputable def a1ToSpecC : A1 ⟶ specC :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

private lemma specMap_comp_toSpecC {R : Type} [CommRing R] (f : ℂ[X] →+* R) (g : ℂ →+* R)
    (h : f.comp Polynomial.C = g) :
    Spec.map (CommRingCat.ofHom f) ≫ a1ToSpecC = Spec.map (CommRingCat.ofHom g) := by
  dsimp only [a1ToSpecC]
  exact (Spec.map_comp (CommRingCat.ofHom Polynomial.C) (CommRingCat.ofHom f)).symm.trans
    (congrArg Spec.map (by rw [← CommRingCat.ofHom_comp, h]))

private lemma negSpec_comp_negSpec : negSpec ≫ negSpec = 𝟙 A1 := by
  dsimp only [negSpec]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext negAlg_negAlg))).trans (Spec.map_id _)

private lemma negSpec_comp_p : negSpec ≫ a1ToSpecC = a1ToSpecC :=
  specMap_comp_toSpecC negAlg.toRingHom Polynomial.C (RingHom.ext negAlg.commutes)

private lemma sqSpec_comp_p : sqSpec ≫ a1ToSpecC = a1ToSpecC :=
  specMap_comp_toSpecC sqAlg.toRingHom Polynomial.C (RingHom.ext sqAlg.commutes)

private lemma isIso_specMap_equiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
  ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom),
    by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; simp,
    by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; simp⟩

private noncomputable local instance instOpenAway0 : IsOpenImmersion away0 := by
  have _ : IsIso (Spec.map (CommRingCat.ofHom awayEquiv0.toRingHom)) :=
    isIso_specMap_equiv awayEquiv0
  have h2 : IsOpenImmersion (Proj.awayι grS2 x0 hx0 zero_lt_one) := by
    rw [← Proj.basicOpenIsoSpec_inv_ι]; infer_instance
  exact MorphismProperty.comp_mem @IsOpenImmersion
    (Spec.map (CommRingCat.ofHom awayEquiv0.toRingHom)) _ inferInstance h2

private noncomputable local instance instOpenAway1 : IsOpenImmersion away1 := by
  have _ : IsIso (Spec.map (CommRingCat.ofHom awayEquiv1.toRingHom)) :=
    isIso_specMap_equiv awayEquiv1
  have h2 : IsOpenImmersion (Proj.awayι grS2 x1 hx1 zero_lt_one) := by
    rw [← Proj.basicOpenIsoSpec_inv_ι]; infer_instance
  exact MorphismProperty.comp_mem @IsOpenImmersion
    (Spec.map (CommRingCat.ofHom awayEquiv1.toRingHom)) _ inferInstance h2

private lemma range_comp_of_isIso {W Y Z : Scheme.{0}} (f : W ⟶ Y) (g : Y ⟶ Z) [IsIso f] :
    Set.range (f ≫ g).base = Set.range g.base := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨f.base w, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨(inv f).base y, ?_⟩
    change ((inv f ≫ f) ≫ g).base y = g.base y
    rw [IsIso.inv_hom_id, Category.id_comp]

private lemma range_away0 : Set.range away0.base = (U0 : Set P1) := by
  have _ : IsIso (Spec.map (CommRingCat.ofHom awayEquiv0.toRingHom)) :=
    isIso_specMap_equiv awayEquiv0
  exact (range_comp_of_isIso (Spec.map (CommRingCat.ofHom awayEquiv0.toRingHom)) _).trans
    ((range_comp_of_isIso (Proj.basicOpenIsoSpec grS2 x0 hx0 zero_lt_one).inv U0.ι).trans
      Subtype.range_coe)

private lemma range_away1 : Set.range away1.base = (U1 : Set P1) := by
  have _ : IsIso (Spec.map (CommRingCat.ofHom awayEquiv1.toRingHom)) :=
    isIso_specMap_equiv awayEquiv1
  exact (range_comp_of_isIso (Spec.map (CommRingCat.ofHom awayEquiv1.toRingHom)) _).trans
    ((range_comp_of_isIso (Proj.basicOpenIsoSpec grS2 x1 hx1 zero_lt_one).inv U1.ι).trans
      Subtype.range_coe)

private lemma away0_comp_p1 : away0 ≫ p1 = a1ToSpecC := by
  let a0 := CommRingCat.ofHom (algebraMap ℂ (grS2 0))
  let f0 := CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom grS2 (Submonoid.powers x0))
  let e0 := CommRingCat.ofHom awayEquiv0.toRingHom
  have h1 : away0 ≫ p1 = Spec.map e0 ≫ Spec.map f0 ≫ Spec.map a0 := by
    change (Spec.map e0 ≫ Proj.awayι grS2 x0 hx0 zero_lt_one) ≫
      Proj.toSpecZero grS2 ≫ Spec.map a0 = _
    rw [Category.assoc, ← Category.assoc (Proj.awayι _ _ _ _), Proj.awayι_toSpecZero]
  have h2 : Spec.map e0 ≫ Spec.map f0 ≫ Spec.map a0 = Spec.map (a0 ≫ f0 ≫ e0) := by
    rw [← Spec.map_comp a0 f0, ← Spec.map_comp (a0 ≫ f0) e0, Category.assoc]
  exact h1.trans (h2.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c =>
    awayEquiv0.symm.injective ((awayEquiv0.symm_apply_apply _).trans
      (eval₂_C (awayChartCHom 0) (awayChartTElt 0 1)).symm)))))

private lemma away1_comp_p1 : away1 ≫ p1 = a1ToSpecC := by
  let a0 := CommRingCat.ofHom (algebraMap ℂ (grS2 0))
  let f1 := CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom grS2 (Submonoid.powers x1))
  let e1 := CommRingCat.ofHom awayEquiv1.toRingHom
  have h1 : away1 ≫ p1 = Spec.map e1 ≫ Spec.map f1 ≫ Spec.map a0 := by
    change (Spec.map e1 ≫ Proj.awayι grS2 x1 hx1 zero_lt_one) ≫
      Proj.toSpecZero grS2 ≫ Spec.map a0 = _
    rw [Category.assoc, ← Category.assoc (Proj.awayι _ _ _ _), Proj.awayι_toSpecZero]
  have h2 : Spec.map e1 ≫ Spec.map f1 ≫ Spec.map a0 = Spec.map (a0 ≫ f1 ≫ e1) := by
    rw [← Spec.map_comp a0 f1, ← Spec.map_comp (a0 ≫ f1) e1, Category.assoc]
  exact h1.trans (h2.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c =>
    awayEquiv1.symm.injective ((awayEquiv1.symm_apply_apply _).trans
      (eval₂_C (awayChartCHom 1) (awayChartTElt 1 0)).symm)))))

private noncomputable abbrev LocX : Type := Localization.Away (X : ℂ[X])

private noncomputable def awayToX01 (i j : Fin 2) (hij : i ≠ j) :
    HomogeneousLocalization.Away grS2 (MvPolynomial.X i) →+*
      HomogeneousLocalization.Away grS2 x01 :=
  (Polynomial.eval₂RingHom
    ((HomogeneousLocalization.fromZeroRingHom grS2 (Submonoid.powers x01)).comp
      (algebraMap ℂ (grS2 0)))
    (HomogeneousLocalization.Away.mk grS2 hx01 1 ((MvPolynomial.X j : S2) ^ 2)
      (show ((MvPolynomial.X j : S2) ^ 2).IsHomogeneous (1 • 2) by
        rw [one_smul]; exact (MvPolynomial.isHomogeneous_X ℂ j).pow 2))).comp
    (awayChartEquiv i j hij).toRingHom

private lemma awayToX01_unit (i j : Fin 2) (hij : i ≠ j) :
    IsUnit (algebraMap S2 (Localization.Away x01) (MvPolynomial.X i)) := by
  refine IsUnit.of_mul_eq_one
    (algebraMap S2 (Localization.Away x01) (MvPolynomial.X j) *
      IsLocalization.Away.invSelf (S := Localization.Away x01) x01) ?_
  rw [← mul_assoc, ← map_mul, show (MvPolynomial.X i : S2) * MvPolynomial.X j = x01 by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rfl
    · exact mul_comm x1 x0
    · exact absurd rfl hij]
  exact IsLocalization.Away.mul_invSelf x01

private lemma awayToX01_val (i j : Fin 2) (hij : i ≠ j)
    (z : HomogeneousLocalization.Away grS2 (MvPolynomial.X i)) :
    (awayToX01 i j hij z).val =
      IsLocalization.Away.lift (MvPolynomial.X i) (awayToX01_unit i j hij) z.val := by
  let _ : GradedRing grS2 := MvPolynomial.gradedAlgebra
  let xi : S2 := MvPolynomial.X i
  let xj : S2 := MvPolynomial.X j
  have hxi : xi ∈ grS2 1 := MvPolynomial.isHomogeneous_X ℂ i
  have hxij : xi * xj = x01 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rfl
    · exact mul_comm x1 x0
    · exact absurd rfl hij
  let vHom : HomogeneousLocalization.Away grS2 xi →+* Localization.Away x01 :=
    { toFun := fun w => (awayToX01 i j hij w).val
      map_one' := by rw [map_one, HomogeneousLocalization.val_one]
      map_zero' := by rw [map_zero, HomogeneousLocalization.val_zero]
      map_add' := fun _ _ => by rw [map_add, HomogeneousLocalization.val_add]
      map_mul' := fun _ _ => by rw [map_mul, HomogeneousLocalization.val_mul] }
  let lift01 : Localization.Away xi →+* Localization.Away x01 :=
    IsLocalization.Away.lift xi (awayToX01_unit i j hij)
  let rHom : HomogeneousLocalization.Away grS2 xi →+* Localization.Away x01 :=
    { toFun := fun w => lift01 w.val
      map_one' := by rw [HomogeneousLocalization.val_one, map_one]
      map_zero' := by rw [HomogeneousLocalization.val_zero, map_zero]
      map_add' := fun _ _ => by rw [HomogeneousLocalization.val_add, map_add]
      map_mul' := fun _ _ => by rw [HomogeneousLocalization.val_mul, map_mul] }
  suffices h : vHom.comp (awayChartEquiv i j hij).symm.toRingHom =
      rHom.comp (awayChartEquiv i j hij).symm.toRingHom by
    have hz := RingHom.congr_fun h (awayChartEquiv i j hij z)
    change vHom ((awayChartEquiv i j hij).symm (awayChartEquiv i j hij z)) =
      rHom ((awayChartEquiv i j hij).symm (awayChartEquiv i j hij z)) at hz
    rw [RingEquiv.symm_apply_apply] at hz
    exact hz
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · have hl : (awayToX01 i j hij ((awayChartEquiv i j hij).symm (C c))).val =
        algebraMap S2 (Localization.Away x01) (MvPolynomial.C c) := by
      have happ : awayToX01 i j hij ((awayChartEquiv i j hij).symm (C c)) =
          HomogeneousLocalization.fromZeroRingHom grS2 (Submonoid.powers x01)
            (algebraMap ℂ (grS2 0) c) := by
        dsimp only [awayToX01, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingEquiv.coe_toRingHom]
        rw [RingEquiv.apply_symm_apply]; exact eval₂_C _ _
      rw [happ]; exact fromZero_val x01 c
    have hr : ((awayChartEquiv i j hij).symm (C c)).val =
        algebraMap S2 (Localization.Away xi) (MvPolynomial.C c) := by
      change (awayChartBwd i j (C c)).val = _
      rw [show awayChartBwd i j (C c) = awayChartCHom i c from eval₂_C _ _]
      exact fromZero_val xi c
    change (awayToX01 i j hij ((awayChartEquiv i j hij).symm (C c))).val =
      lift01 ((awayChartEquiv i j hij).symm (C c)).val
    rw [hl, hr]; exact (away_lift_eq xi (algebraMap S2 (Localization.Away x01))
      (awayToX01_unit i j hij) _).symm
  · have hl : (awayToX01 i j hij ((awayChartEquiv i j hij).symm X)).val =
        Localization.mk (xj ^ 2) (⟨x01, ⟨1, pow_one x01⟩⟩ : Submonoid.powers x01) := by
      have happ : awayToX01 i j hij ((awayChartEquiv i j hij).symm X) =
          HomogeneousLocalization.Away.mk grS2 hx01 1 (xj ^ 2)
            (show (xj ^ 2).IsHomogeneous (1 • 2) by
              rw [one_smul]; exact (MvPolynomial.isHomogeneous_X ℂ j).pow 2) := by
        dsimp only [awayToX01, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingEquiv.coe_toRingHom]
        rw [RingEquiv.apply_symm_apply]; exact eval₂_X _ _
      rw [happ]; dsimp only [HomogeneousLocalization.Away.mk]
      rw [HomogeneousLocalization.val_mk]
      exact congrArg (Localization.mk _) (Subtype.ext (pow_one x01))
    have hr : ((awayChartEquiv i j hij).symm X).val =
        Localization.mk xj (⟨xi, ⟨1, pow_one xi⟩⟩ : Submonoid.powers xi) := by
      change (awayChartBwd i j X).val = _
      rw [show awayChartBwd i j X = awayChartTElt i j from eval₂_X _ _]
      exact awayChartTElt_val i j
    change (awayToX01 i j hij ((awayChartEquiv i j hij).symm X)).val =
      lift01 ((awayChartEquiv i j hij).symm X).val
    rw [hl, hr, eq_comm]
    refine away_lift_mk xi (algebraMap S2 (Localization.Away x01)) (awayToX01_unit i j hij)
      xj _ _ ?_
    dsimp only
    apply (IsLocalization.map_units (Localization.Away x01)
      (⟨x01, ⟨1, pow_one x01⟩⟩ : Submonoid.powers x01)).mul_right_cancel
    rw [mul_right_comm, Localization.mk_eq_mk', IsLocalization.mk'_spec, ← map_mul, ← map_mul,
      ← hxij]
    congr 1; ring

private lemma awayToX01_comp_awayι (i j : Fin 2) (hij : i ≠ j) :
    Spec.map (CommRingCat.ofHom (awayToX01 i j hij)) ≫
      Proj.awayι grS2 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X ℂ i) zero_lt_one =
    Proj.awayι grS2 x01 hx01 zero_lt_two := by
  let _ : GradedRing grS2 := MvPolynomial.gradedAlgebra
  let xi : S2 := MvPolynomial.X i
  have hxi : xi ∈ grS2 1 := MvPolynomial.isHomogeneous_X ℂ i
  have hdvd : xi ∣ x01 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨x1, rfl⟩
    · exact ⟨x0, mul_comm x0 x1⟩
    · exact absurd rfl hij
  have hle : Proj.basicOpen grS2 x01 ≤ Proj.basicOpen grS2 xi :=
    Proj.basicOpen_mono grS2 xi x01 hdvd
  let isoI := Proj.basicOpenIsoSpec grS2 xi hxi zero_lt_one
  let iso01 := Proj.basicOpenIsoSpec grS2 x01 hx01 zero_lt_two
  have hsec : Proj.awayToSection grS2 xi ≫ P1.presheaf.map (homOfLE hle).op =
      CommRingCat.ofHom (awayToX01 i j hij) ≫ Proj.awayToSection grS2 x01 := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => Subtype.ext (_root_.funext fun y => ?_))
    have _ : y.1.asHomogeneousIdeal.toIdeal.IsPrime := y.1.isPrime
    obtain ⟨nd, rfl⟩ : ∃ nd, HomogeneousLocalization.mk nd = z :=
      Quotient.inductionOn' z fun nd => ⟨nd, rfl⟩
    let z' := awayToX01 i j hij (HomogeneousLocalization.mk nd)
    have hval' : z'.val = IsLocalization.Away.lift xi (awayToX01_unit i j hij)
        (HomogeneousLocalization.mk nd).val := awayToX01_val i j hij _
    change (((Proj.awayToSection grS2 xi).hom (HomogeneousLocalization.mk nd)).1
        ⟨y.1, hle y.2⟩) = (((Proj.awayToSection grS2 x01).hom z').1 y)
    rw [HomogeneousLocalization.ext_iff_val]
    obtain ⟨nd', hnd'⟩ : ∃ nd', HomogeneousLocalization.mk nd' = z' :=
      Quotient.inductionOn' z' fun nd' => ⟨nd', rfl⟩
    rw [← hnd'] at hval' ⊢
    rcases nd with ⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, hpow⟩
    rcases nd' with ⟨d', ⟨num', hnum'⟩, ⟨den', hden'⟩, hpow'⟩
    have hden_y : den ∈ y.1.asHomogeneousIdeal.toIdeal.primeCompl :=
      Submonoid.powers_le.mpr (hle y.2) hpow
    have hden'_y : den' ∈ y.1.asHomogeneousIdeal.toIdeal.primeCompl :=
      Submonoid.powers_le.mpr y.2 hpow'
    change Localization.mk num ⟨den, hden_y⟩ = Localization.mk num' ⟨den', hden'_y⟩
    simp only [HomogeneousLocalization.val_mk, Localization.mk_eq_mk'] at hval'
    have hspec : algebraMap S2 (Localization.Away x01) (num' * den) =
        algebraMap S2 (Localization.Away x01) (num * den') := by
      rw [map_mul, map_mul]
      have h1 := congrArg (· * algebraMap S2 (Localization.Away x01) den *
        algebraMap S2 (Localization.Away x01) den') hval'
      have hl : IsLocalization.mk' (Localization.Away x01) num' ⟨den', hpow'⟩ *
          algebraMap S2 (Localization.Away x01) den *
          algebraMap S2 (Localization.Away x01) den' =
          algebraMap S2 (Localization.Away x01) num' *
          algebraMap S2 (Localization.Away x01) den := by
        rw [mul_right_comm, IsLocalization.mk'_spec]
      have hr : (IsLocalization.Away.lift xi (awayToX01_unit i j hij)
          (IsLocalization.mk' (Localization.Away xi) num ⟨den, hpow⟩)) *
          algebraMap S2 (Localization.Away x01) den *
          algebraMap S2 (Localization.Away x01) den' =
          algebraMap S2 (Localization.Away x01) num *
          algebraMap S2 (Localization.Away x01) den' := by
        rw [← away_lift_eq xi (algebraMap S2 (Localization.Away x01))
            (awayToX01_unit i j hij) den, ← map_mul, IsLocalization.mk'_spec,
          away_lift_eq xi (algebraMap S2 (Localization.Away x01)) (awayToX01_unit i j hij)]
      exact hl.symm.trans (h1.trans hr)
    obtain ⟨⟨s, hs⟩, hseq⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers x01) (Localization.Away x01)).mp hspec
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨⟨s, Submonoid.powers_le.mpr y.2 hs⟩, by
      dsimp only at hseq ⊢
      calc s * (den' * num) = s * (num * den') := by ring
        _ = s * (num' * den) := hseq.symm
        _ = s * (den * num') := by ring⟩
  have hopen_nat : ∀ {V W : (Proj grS2).Opens} (hVW : V ≤ W),
      (Proj grS2).homOfLE hVW ≫ W.toSpecΓ =
        V.toSpecΓ ≫ Spec.map ((Proj grS2).presheaf.map (homOfLE hVW).op) := by
    intro V W hVW
    let X : Scheme.{0} := Proj grS2
    have htop : W.topIso.inv ≫ (X.homOfLE hVW).appTop =
        X.presheaf.map (homOfLE hVW).op ≫ V.topIso.inv := by
      have hw : W.topIso.inv = W.ι.appLE W ⊤ (fun y _ => y.2) := by
        symm; dsimp only [Scheme.Opens.topIso_inv, Scheme.Hom.appLE]; congr 2
      have hv : V.topIso.inv = V.ι.appLE V ⊤ (fun y _ => y.2) := by
        symm; dsimp only [Scheme.Opens.topIso_inv, Scheme.Hom.appLE]; congr 2
      have hc : ∀ {k1 k2 : (V : Scheme.{0}) ⟶ X} (h : k1 = k2) (hl : ⊤ ≤ k1 ⁻¹ᵁ W),
          k1.appLE W ⊤ hl = k2.appLE W ⊤ (h ▸ hl) := by rintro _ _ rfl _; rfl
      have hlhs : W.topIso.inv ≫ (X.homOfLE hVW).appTop =
          V.ι.appLE W ⊤ (fun y _ => hVW y.2) := by
        have ht : (X.homOfLE hVW).appTop = (X.homOfLE hVW).appLE ⊤ ⊤ (fun _ _ => trivial) := by
          dsimp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
          refine ((congrArg ((X.homOfLE hVW).app ⊤ ≫ ·)
            ((congrArg (V : Scheme.{0}).presheaf.map
              (Subsingleton.elim _ (𝟙 (Opposite.op (⊤ : (V : Scheme.{0}).Opens))))).trans
              (CategoryTheory.Functor.map_id (V : Scheme.{0}).presheaf _))).trans
            (Category.comp_id _)).symm
        exact (congrArg₂ CategoryStruct.comp hw ht).trans
          ((Scheme.Hom.appLE_comp_appLE (X.homOfLE hVW) W.ι W ⊤ ⊤
            (fun y _ => y.2) (fun _ _ => trivial)).trans
            (hc (Scheme.homOfLE_ι (X := X) hVW) _))
      have hrhs : X.presheaf.map (homOfLE hVW).op ≫ V.topIso.inv =
          V.ι.appLE W ⊤ (fun y _ => hVW y.2) := by
        let f1 := ((TopologicalSpace.Opens.map V.ι.base).map (homOfLE hVW)).op
        let f2 : Opposite.op (V.ι ⁻¹ᵁ V) ⟶ Opposite.op (⊤ : (V : Scheme.{0}).Opens) :=
          (homOfLE (fun y _ => y.2)).op
        let f3 : Opposite.op (V.ι ⁻¹ᵁ W) ⟶ Opposite.op (⊤ : (V : Scheme.{0}).Opens) :=
          (homOfLE (fun y _ => hVW y.2)).op
        have hnat : X.presheaf.map (homOfLE hVW).op ≫ V.ι.app V =
            V.ι.app W ≫ (V : Scheme.{0}).presheaf.map f1 :=
          V.ι.naturality (homOfLE hVW).op
        rw [hv]
        exact ((Category.assoc (X.presheaf.map (homOfLE hVW).op) (V.ι.app V)
            ((V : Scheme.{0}).presheaf.map f2)).symm.trans
          (congrArg (· ≫ (V : Scheme.{0}).presheaf.map f2) hnat)).trans
          ((Category.assoc (V.ι.app W) ((V : Scheme.{0}).presheaf.map f1)
              ((V : Scheme.{0}).presheaf.map f2)).trans
            (congrArg (V.ι.app W ≫ ·)
              (((V : Scheme.{0}).presheaf.map_comp f1 f2).symm.trans
                (congrArg (V : Scheme.{0}).presheaf.map (Subsingleton.elim (f1 ≫ f2) f3)))))
      exact hlhs.trans hrhs.symm
    dsimp only [Scheme.Opens.toSpecΓ]
    rw [Category.assoc, Scheme.toSpecΓ_naturality_assoc (X.homOfLE hVW), ← Spec.map_comp, htop,
      Spec.map_comp]
  have htoSpec : (Proj grS2).homOfLE hle ≫ isoI.hom =
      iso01.hom ≫ Spec.map (CommRingCat.ofHom (awayToX01 i j hij)) := by
    let sI := Proj.awayToSection grS2 xi
    let s01 := Proj.awayToSection grS2 x01
    let res := (Proj grS2).presheaf.map (homOfLE hle).op
    let m := CommRingCat.ofHom (awayToX01 i j hij)
    have h1 : (Proj grS2).homOfLE hle ≫ isoI.hom =
        ((Proj grS2).homOfLE hle ≫ (Proj.basicOpen grS2 xi).toSpecΓ) ≫ Spec.map sI :=
      (Category.assoc _ _ _).symm
    have h2 : ((Proj grS2).homOfLE hle ≫ (Proj.basicOpen grS2 xi).toSpecΓ) ≫ Spec.map sI =
        (Proj.basicOpen grS2 x01).toSpecΓ ≫ (Spec.map res ≫ Spec.map sI) :=
      (congrArg (· ≫ Spec.map sI) (hopen_nat hle)).trans (Category.assoc _ _ _)
    have h3 : (Proj.basicOpen grS2 x01).toSpecΓ ≫ (Spec.map res ≫ Spec.map sI) =
        iso01.hom ≫ Spec.map m :=
      (congrArg ((Proj.basicOpen grS2 x01).toSpecΓ ≫ ·)
        ((Spec.map_comp sI res).symm.trans
          ((congrArg Spec.map hsec).trans (Spec.map_comp m s01)))).trans
        (Category.assoc _ _ _).symm
    exact h1.trans (h2.trans h3)
  have hinv : Spec.map (CommRingCat.ofHom (awayToX01 i j hij)) ≫ isoI.inv =
      iso01.inv ≫ (Proj grS2).homOfLE hle :=
    (cancel_mono isoI.hom).mp
      ((Category.assoc _ isoI.inv isoI.hom).trans
        ((congrArg _ isoI.inv_hom_id).trans
          ((Category.comp_id _).trans
            ((iso01.inv_hom_id_assoc _).symm.trans
              ((congrArg (iso01.inv ≫ ·) htoSpec.symm).trans
                (Category.assoc iso01.inv ((Proj grS2).homOfLE hle) isoI.hom).symm)))))
  exact ((Category.assoc _ isoI.inv (Proj.basicOpen grS2 xi).ι).symm.trans
    (congrArg (· ≫ (Proj.basicOpen grS2 xi).ι) hinv)).trans
    ((Category.assoc iso01.inv ((Proj grS2).homOfLE hle) (Proj.basicOpen grS2 xi).ι).trans
      (congrArg (iso01.inv ≫ ·) (Scheme.homOfLE_ι (X := Proj grS2) hle)))

private noncomputable def ev01RingHom : S2 →+* LocX :=
  (MvPolynomial.aeval ![1, algebraMap ℂ[X] LocX X]).toRingHom

private lemma ev01_x01_isUnit : IsUnit (ev01RingHom x01) := by
  have heq : ev01RingHom x01 = algebraMap ℂ[X] LocX X := by simp [ev01RingHom, x01, x0, x1]
  rw [heq]
  exact IsLocalization.map_units LocX (⟨X, ⟨1, pow_one X⟩⟩ : Submonoid.powers (X : ℂ[X]))

private noncomputable def fwd01 : HomogeneousLocalization.Away grS2 x01 →+* LocX where
  toFun z := IsLocalization.Away.lift (g := ev01RingHom) x01 ev01_x01_isUnit z.val
  map_one' := by rw [HomogeneousLocalization.val_one, map_one]
  map_zero' := by rw [HomogeneousLocalization.val_zero, map_zero]
  map_add' _ _ := by rw [HomogeneousLocalization.val_add, map_add]
  map_mul' _ _ := by rw [HomogeneousLocalization.val_mul, map_mul]

private noncomputable def g0To01 : ℂ[X] →+* HomogeneousLocalization.Away grS2 x01 :=
  (awayToX01 0 1 (by omega)).comp awayEquiv0.symm.toRingHom

private noncomputable def uInv01 : HomogeneousLocalization.Away grS2 x01 :=
  let _ : GradedRing grS2 := MvPolynomial.gradedAlgebra
  HomogeneousLocalization.Away.mk grS2 hx01 1 (x0 ^ 2)
    (show (x0 ^ 2).IsHomogeneous (1 • 2) by rw [one_smul]; exact hx0.pow 2)

private lemma awayToX01_symm_C_val (i j : Fin 2) (hij : i ≠ j) (c : ℂ) :
    (awayToX01 i j hij ((awayChartEquiv i j hij).symm (C c))).val =
      algebraMap S2 (Localization.Away x01) (MvPolynomial.C c) := by
  let _ : GradedRing grS2 := MvPolynomial.gradedAlgebra
  have happ : awayToX01 i j hij ((awayChartEquiv i j hij).symm (C c)) =
      HomogeneousLocalization.fromZeroRingHom grS2 (Submonoid.powers x01)
        (algebraMap ℂ (grS2 0) c) := by
    dsimp only [awayToX01, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom]
    rw [RingEquiv.apply_symm_apply]; exact eval₂_C _ _
  rw [happ]; exact fromZero_val x01 c

private lemma awayToX01_symm_X_val (i j : Fin 2) (hij : i ≠ j) :
    (awayToX01 i j hij ((awayChartEquiv i j hij).symm X)).val =
      Localization.mk ((MvPolynomial.X j : S2) ^ 2)
        (⟨x01, ⟨1, pow_one x01⟩⟩ : Submonoid.powers x01) := by
  let _ : GradedRing grS2 := MvPolynomial.gradedAlgebra
  have happ : awayToX01 i j hij ((awayChartEquiv i j hij).symm X) =
      HomogeneousLocalization.Away.mk grS2 hx01 1 ((MvPolynomial.X j : S2) ^ 2)
        (show ((MvPolynomial.X j : S2) ^ 2).IsHomogeneous (1 • 2) by
          rw [one_smul]; exact (MvPolynomial.isHomogeneous_X ℂ j).pow 2) := by
    dsimp only [awayToX01, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom]
    rw [RingEquiv.apply_symm_apply]; exact eval₂_X _ _
  rw [happ]; dsimp only [HomogeneousLocalization.Away.mk]
  rw [HomogeneousLocalization.val_mk]
  exact congrArg (Localization.mk _) (Subtype.ext (pow_one x01))

private lemma g0To01_X_val :
    (g0To01 X).val = Localization.mk (x1 ^ 2) (⟨x01, ⟨1, pow_one x01⟩⟩ : Submonoid.powers x01) :=
  awayToX01_symm_X_val 0 1 (by omega)

private lemma uInv01_val :
    uInv01.val = Localization.mk (x0 ^ 2) (⟨x01, ⟨1, pow_one x01⟩⟩ : Submonoid.powers x01) := by
  dsimp only [uInv01, HomogeneousLocalization.Away.mk]
  rw [HomogeneousLocalization.val_mk]
  exact congrArg (Localization.mk _) (Subtype.ext (pow_one x01))

private lemma g0To01_C_val (c : ℂ) :
    (g0To01 (C c)).val = algebraMap S2 (Localization.Away x01) (MvPolynomial.C c) :=
  awayToX01_symm_C_val 0 1 (by omega) c

private lemma g0To01_X_mul_uInv01 : g0To01 X * uInv01 = 1 := by
  have hmul : x1 ^ 2 * x0 ^ 2 = x01 * x01 := by dsimp only [x01]; ring
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_one, g0To01_X_val, uInv01_val, Localization.mk_mul,
    ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, Submonoid.coe_mul, one_mul, mul_one, hmul]⟩

private lemma g0To01_X_isUnit : IsUnit (g0To01 X) :=
  IsUnit.of_mul_eq_one uInv01 g0To01_X_mul_uInv01

private noncomputable def bwd01 : LocX →+* HomogeneousLocalization.Away grS2 x01 :=
  IsLocalization.Away.lift (g := g0To01) (X : ℂ[X]) g0To01_X_isUnit

private lemma bwd01_eq (p : ℂ[X]) : bwd01 (algebraMap ℂ[X] LocX p) = g0To01 p :=
  away_lift_eq (X : ℂ[X]) g0To01 g0To01_X_isUnit p

private lemma locX_ringHom_ext {R : Type} [CommRing R] {f1 f2 : LocX →+* R}
    (h : ∀ p : ℂ[X], f1 (algebraMap ℂ[X] LocX p) = f2 (algebraMap ℂ[X] LocX p)) : f1 = f2 := by
  ext w
  obtain ⟨⟨p, s⟩, hws⟩ := IsLocalization.surj (Submonoid.powers (X : ℂ[X])) w
  have hu : IsUnit (f1 (algebraMap ℂ[X] LocX s.1)) :=
    (IsLocalization.map_units LocX s).map f1
  apply hu.mul_right_cancel
  calc f1 w * f1 (algebraMap ℂ[X] LocX s.1)
      = f1 (algebraMap ℂ[X] LocX p) := by rw [← map_mul, hws]
    _ = f2 (algebraMap ℂ[X] LocX p) := h p
    _ = f2 w * f1 (algebraMap ℂ[X] LocX s.1) := by rw [← hws, map_mul, h s.1]

private lemma g0To01_X_pow_val (m : ℕ) :
    ((g0To01 X) ^ m).val =
      Localization.mk (x1 ^ (2 * m)) (⟨x01 ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers x01) := by
  induction m with
  | zero =>
    rw [pow_zero, HomogeneousLocalization.val_one, ← Localization.mk_one]
    exact congrArg (Localization.mk 1) (Subtype.ext (pow_zero x01).symm)
  | succ m ih =>
    rw [pow_succ, HomogeneousLocalization.val_mul, ih, g0To01_X_val, Localization.mk_mul]
    rw [show x1 ^ (2 * m) * x1 ^ 2 = x1 ^ (2 * (m + 1)) by rw [mul_add, mul_one, pow_add]]
    exact congrArg (Localization.mk _) (Subtype.ext (pow_succ x01 m).symm)

private lemma uInv01_pow_val (m : ℕ) :
    (uInv01 ^ m).val =
      Localization.mk (x0 ^ (2 * m)) (⟨x01 ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers x01) := by
  induction m with
  | zero =>
    rw [pow_zero, HomogeneousLocalization.val_one, ← Localization.mk_one]
    exact congrArg (Localization.mk 1) (Subtype.ext (pow_zero x01).symm)
  | succ m ih =>
    rw [pow_succ, HomogeneousLocalization.val_mul, ih, uInv01_val, Localization.mk_mul]
    rw [show x0 ^ (2 * m) * x0 ^ 2 = x0 ^ (2 * (m + 1)) by rw [mul_add, mul_one, pow_add]]
    exact congrArg (Localization.mk _) (Subtype.ext (pow_succ x01 m).symm)

private lemma x01_monomial_id (a b k : ℕ) (h : a + b = 2 * k) (c : ℂ) :
    MvPolynomial.C c * x1 ^ (2 * b) * x0 ^ (2 * k) * x01 ^ k =
      MvPolynomial.C c * x0 ^ a * x1 ^ b * (x01 ^ b * x01 ^ k) := by
  have he0 : 2 * k + k = a + (b + k) := by omega
  have hl : x1 ^ (2 * b) * (x0 ^ (2 * k) * x01 ^ k) =
      x0 ^ (2 * k + k) * x1 ^ (2 * b + k) := by
    simp only [x01, mul_pow, pow_add]; ring
  have hr : x0 ^ a * x1 ^ b * (x01 ^ b * x01 ^ k) =
      x0 ^ (a + (b + k)) * x1 ^ (2 * b + k) := by
    simp only [x01, mul_pow, pow_add, two_mul]; ring
  calc MvPolynomial.C c * x1 ^ (2 * b) * x0 ^ (2 * k) * x01 ^ k
      = MvPolynomial.C c * (x1 ^ (2 * b) * (x0 ^ (2 * k) * x01 ^ k)) := by ring
    _ = MvPolynomial.C c * (x0 ^ a * x1 ^ b * (x01 ^ b * x01 ^ k)) := by rw [hl, he0, ← hr]
    _ = MvPolynomial.C c * x0 ^ a * x1 ^ b * (x01 ^ b * x01 ^ k) := by ring

private lemma bwd01_fwd01_id (z : HomogeneousLocalization.Away grS2 x01) :
    bwd01 (fwd01 z) = z := by
  have hev0 : ev01RingHom x0 = 1 := by simp [ev01RingHom, x0]
  have hev1 : ev01RingHom x1 = algebraMap ℂ[X] LocX X := by simp [ev01RingHom, x1]
  have hev01 : ev01RingHom x01 = algebraMap ℂ[X] LocX X := by
    rw [x01, map_mul, hev0, hev1, one_mul]
  have hbwd_inv : bwd01 (IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X])) = uInv01 := by
    have h1 : g0To01 X * bwd01 (IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X])) = 1 := by
      rw [← bwd01_eq X, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    calc bwd01 (IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X]))
        = (uInv01 * g0To01 X) * bwd01 (IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X])) := by
          rw [mul_comm uInv01, g0To01_X_mul_uInv01, one_mul]
      _ = uInv01 := by rw [mul_assoc, h1, mul_one]
  induction z using Quotient.inductionOn' with
  | h nd =>
    rcases nd with ⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hdk⟩⟩
    dsimp only at hdk
    have hx01k : (x01 ^ k).IsHomogeneous (2 * k) := hx01.pow k
    have hden_ne : den ≠ 0 :=
      hdk ▸ pow_ne_zero k (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
    have hd_eq : d = 2 * k := MvPolynomial.IsHomogeneous.inj_right hden (hdk ▸ hx01k) hden_ne
    have hnum_2k : num.IsHomogeneous (2 * k) := hd_eq ▸ hnum
    change bwd01 (fwd01 (HomogeneousLocalization.mk _)) = HomogeneousLocalization.mk _
    have hfwd : fwd01 (HomogeneousLocalization.mk ⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hdk⟩⟩) =
        ev01RingHom num * (IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X])) ^ k := by
      change IsLocalization.Away.lift (g := ev01RingHom) x01 ev01_x01_isUnit
        (HomogeneousLocalization.mk _).val = _
      rw [HomogeneousLocalization.val_mk]
      refine away_lift_mk x01 ev01RingHom ev01_x01_isUnit num ⟨den, ⟨k, hdk⟩⟩ _ ?_
      dsimp only
      rw [show ev01RingHom den = (algebraMap ℂ[X] LocX X) ^ k by rw [← hdk, map_pow, hev01],
        mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _),
        IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    have hrhs : (HomogeneousLocalization.mk ⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hdk⟩⟩ :
        HomogeneousLocalization.Away grS2 x01).val =
        Localization.mk num (⟨x01 ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers x01) := by
      rw [HomogeneousLocalization.val_mk]; congr 1; exact Subtype.ext hdk.symm
    rw [hfwd, map_mul, map_pow, hbwd_inv, HomogeneousLocalization.ext_iff_val,
      HomogeneousLocalization.val_mul, hrhs, uInv01_pow_val k]
    change hlValHom x01 (bwd01 (ev01RingHom num)) * _ = _
    conv_lhs => rw [num.as_sum]
    conv_rhs => rw [num.as_sum]
    rw [map_sum, map_sum, map_sum, Finset.sum_mul, loc_mk_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    change (bwd01 (ev01RingHom (MvPolynomial.monomial e (num.coeff e)))).val * _ = _
    have hdeg : e 0 + e 1 = 2 * k := by
      have hc : num.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hnum_2k hc
    have hmon : MvPolynomial.monomial e (num.coeff e) =
        MvPolynomial.C (num.coeff e) * x0 ^ (e 0) * x1 ^ (e 1) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      dsimp only [x0, x1]; ring
    have hev_m : ev01RingHom (MvPolynomial.monomial e (num.coeff e)) =
        algebraMap ℂ[X] LocX (C (num.coeff e) * X ^ (e 1)) := by
      rw [hmon, map_mul, map_mul, map_pow, map_pow, hev0, hev1, one_pow, mul_one, map_mul, map_pow]
      congr 1; exact MvPolynomial.aeval_C _ (num.coeff e)
    rw [hev_m, bwd01_eq, map_mul, map_pow, HomogeneousLocalization.val_mul, g0To01_C_val,
      g0To01_X_pow_val (e 1), ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, Submonoid.coe_mul, one_mul, hmon]
    have hid := x01_monomial_id (e 0) (e 1) k hdeg (num.coeff e)
    calc x01 ^ k * (MvPolynomial.C (num.coeff e) * x1 ^ (2 * e 1) * x0 ^ (2 * k))
        = MvPolynomial.C (num.coeff e) * x1 ^ (2 * e 1) * x0 ^ (2 * k) * x01 ^ k := mul_comm _ _
      _ = MvPolynomial.C (num.coeff e) * x0 ^ e 0 * x1 ^ e 1 * (x01 ^ e 1 * x01 ^ k) := hid
      _ = x01 ^ e 1 * x01 ^ k * (MvPolynomial.C (num.coeff e) * x0 ^ e 0 * x1 ^ e 1) :=
          mul_comm _ _

private noncomputable def awayEquiv01 :
    HomogeneousLocalization.Away grS2 x01 ≃+* LocX :=
  RingEquiv.ofRingHom fwd01 bwd01
    (locX_ringHom_ext fun p => by
      have hfg : fwd01.comp g0To01 = algebraMap ℂ[X] LocX :=
        Polynomial.ringHom_ext
          (fun c => by
            change IsLocalization.Away.lift (g := ev01RingHom) x01 ev01_x01_isUnit
              (g0To01 (C c)).val = algebraMap ℂ[X] LocX (C c)
            rw [g0To01_C_val, show IsLocalization.Away.lift (g := ev01RingHom) x01 ev01_x01_isUnit
              (algebraMap S2 (Localization.Away x01) (MvPolynomial.C c)) =
              ev01RingHom (MvPolynomial.C c) from away_lift_eq x01 ev01RingHom ev01_x01_isUnit _]
            exact MvPolynomial.aeval_C _ c)
          (by
            change IsLocalization.Away.lift (g := ev01RingHom) x01 ev01_x01_isUnit
              (g0To01 X).val = algebraMap ℂ[X] LocX X
            rw [g0To01_X_val]
            refine away_lift_mk x01 ev01RingHom ev01_x01_isUnit (x1 ^ 2) _ _ ?_
            dsimp only
            have h1 : ev01RingHom x1 = algebraMap ℂ[X] LocX X := by simp [ev01RingHom, x1]
            have h01 : ev01RingHom x01 = algebraMap ℂ[X] LocX X := by
              simp [ev01RingHom, x01, x0, x1]
            rw [map_pow, h1, h01, sq])
      change fwd01 (bwd01 (algebraMap ℂ[X] LocX p)) = algebraMap ℂ[X] LocX p
      rw [bwd01_eq]; exact RingHom.congr_fun hfg p)
    (RingHom.ext bwd01_fwd01_id)

private noncomputable def locToA1 : Spec (CommRingCat.of LocX) ⟶ A1 :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] LocX))

private noncomputable local instance instOpenLocToA1 : IsOpenImmersion locToA1 :=
  IsOpenImmersion.of_isLocalization (X : ℂ[X])

private lemma range_locToA1 : Set.range locToA1.base = (basicOpenX : Set A1) :=
  PrimeSpectrum.localization_away_comap_range LocX (X : ℂ[X])

private noncomputable def invPolyToLocX : ℂ[X] →+* LocX :=
  Polynomial.eval₂RingHom ((algebraMap ℂ[X] LocX).comp Polynomial.C)
    (IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X]))

private lemma invPolyToLocX_X_isUnit : IsUnit (invPolyToLocX X) := by
  rw [show invPolyToLocX X = IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X]) from eval₂_X _ _]
  refine IsUnit.of_mul_eq_one (algebraMap ℂ[X] LocX X) ?_
  rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (X : ℂ[X])

private noncomputable def invLocHom : LocX →+* LocX :=
  IsLocalization.Away.lift (g := invPolyToLocX) (X : ℂ[X]) invPolyToLocX_X_isUnit

private lemma invLocHom_X :
    invLocHom (algebraMap ℂ[X] LocX X) = IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X]) :=
  (away_lift_eq (X : ℂ[X]) invPolyToLocX invPolyToLocX_X_isUnit X).trans (eval₂_X _ _)

private lemma invLocHom_C (c : ℂ) :
    invLocHom (algebraMap ℂ[X] LocX (C c)) = algebraMap ℂ[X] LocX (C c) :=
  (away_lift_eq (X : ℂ[X]) invPolyToLocX invPolyToLocX_X_isUnit (C c)).trans (eval₂_C _ _)

private lemma invLocHom_inv : invLocHom (IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X])) =
    algebraMap ℂ[X] LocX X := by
  have h1 : IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X]) *
      invLocHom (IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X])) = 1 := by
    simpa only [map_mul, map_one, invLocHom_X] using
      congrArg invLocHom (IsLocalization.Away.mul_invSelf (S := LocX) (X : ℂ[X]))
  calc invLocHom (IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X]))
      = algebraMap ℂ[X] LocX X * (IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X]) *
          invLocHom (IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X]))) := by
        rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
    _ = algebraMap ℂ[X] LocX X := by rw [h1, mul_one]

private lemma invLocHom_comp_self : invLocHom.comp invLocHom = RingHom.id LocX :=
  locX_ringHom_ext fun p => RingHom.congr_fun
    (f := (invLocHom.comp invLocHom).comp (algebraMap ℂ[X] LocX))
    (g := algebraMap ℂ[X] LocX)
    (Polynomial.ringHom_ext
      (fun c => show invLocHom (invLocHom (algebraMap ℂ[X] LocX (C c))) = algebraMap ℂ[X] LocX (C c)
        by rw [invLocHom_C, invLocHom_C])
      (show invLocHom (invLocHom (algebraMap ℂ[X] LocX X)) = algebraMap ℂ[X] LocX X
        by rw [invLocHom_X, invLocHom_inv])) p

private noncomputable def invLocSpec : Spec (CommRingCat.of LocX) ⟶ Spec (CommRingCat.of LocX) :=
  Spec.map (CommRingCat.ofHom invLocHom)

private lemma invLocSpec_comp_self : invLocSpec ≫ invLocSpec = 𝟙 _ := by
  rw [invLocSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp, invLocHom_comp_self,
    CommRingCat.ofHom_id, Spec.map_id]

private lemma locToA1_away0_eq_x01 :
    locToA1 ≫ away0 =
      Spec.map (CommRingCat.ofHom awayEquiv01.toRingHom) ≫
        Proj.awayι grS2 x01 hx01 zero_lt_two := by
  have hring' : (algebraMap ℂ[X] LocX).comp awayEquiv0.toRingHom =
      awayEquiv01.toRingHom.comp (awayToX01 0 1 (by omega)) := by
    ext z
    apply awayEquiv01.symm.injective
    change bwd01 (algebraMap ℂ[X] LocX (awayEquiv0 z)) =
      awayEquiv01.symm (awayEquiv01 (awayToX01 0 1 (by omega) z))
    rw [awayEquiv01.symm_apply_apply, bwd01,
      away_lift_eq (X : ℂ[X]) g0To01 g0To01_X_isUnit]
    change awayToX01 0 1 (by omega) (awayEquiv0.symm (awayEquiv0 z)) = _
    rw [awayEquiv0.symm_apply_apply]
  have h1 : locToA1 ≫ away0 =
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] LocX)) ≫
        Spec.map (CommRingCat.ofHom awayEquiv0.toRingHom)) ≫
        Proj.awayι grS2 x0 hx0 zero_lt_one := (Category.assoc _ _ _).symm
  have h2 : Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] LocX)) ≫
      Spec.map (CommRingCat.ofHom awayEquiv0.toRingHom) =
      Spec.map (CommRingCat.ofHom awayEquiv01.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (awayToX01 0 1 (by omega))) :=
    (Spec.map_comp (CommRingCat.ofHom awayEquiv0.toRingHom)
      (CommRingCat.ofHom (algebraMap ℂ[X] LocX))).symm.trans
      ((congrArg Spec.map (CommRingCat.hom_ext hring')).trans
        (Spec.map_comp (CommRingCat.ofHom (awayToX01 0 1 (by omega)))
          (CommRingCat.ofHom awayEquiv01.toRingHom)))
  exact h1.trans ((congrArg (· ≫ Proj.awayι grS2 x0 hx0 zero_lt_one) h2).trans
    ((Category.assoc _ _ _).trans
      (congrArg (Spec.map (CommRingCat.ofHom awayEquiv01.toRingHom) ≫ ·)
        (awayToX01_comp_awayι 0 1 (by omega)))))

private lemma locToA1_away0_eq_away1 :
    locToA1 ≫ away0 = (invLocSpec ≫ locToA1) ≫ away1 := by
  have h01_ev : ev01RingHom x01 = algebraMap ℂ[X] LocX X := by
    rw [show x01 = x0 * x1 from rfl, map_mul]
    change (MvPolynomial.aeval ![1, algebraMap ℂ[X] LocX X]) (MvPolynomial.X 0) *
      (MvPolynomial.aeval ![1, algebraMap ℂ[X] LocX X]) (MvPolynomial.X 1) = _
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact one_mul _
  have h0_ev : ev01RingHom (x0 ^ 2) = 1 := by
    rw [map_pow]
    change ((MvPolynomial.aeval ![1, algebraMap ℂ[X] LocX X]) (MvPolynomial.X 0)) ^ 2 = 1
    rw [MvPolynomial.aeval_X]
    exact one_pow 2
  have hpoly : (invLocHom.comp (algebraMap ℂ[X] LocX)) =
      (awayEquiv01.toRingHom.comp (awayToX01 1 0 (by omega))).comp awayEquiv1.symm.toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · have hl : (invLocHom.comp (algebraMap ℂ[X] LocX)) (C c) = algebraMap ℂ[X] LocX (C c) :=
        invLocHom_C c
      have hr : fwd01 (awayToX01 1 0 (by omega) (awayEquiv1.symm (C c))) =
          algebraMap ℂ[X] LocX (C c) := by
        change IsLocalization.Away.lift x01 ev01_x01_isUnit
          (awayToX01 1 0 (by omega) ((awayChartEquiv 1 0 (by omega)).symm (C c))).val = _
        rw [awayToX01_symm_C_val 1 0 (by omega) c,
          away_lift_eq x01 ev01RingHom ev01_x01_isUnit]
        exact MvPolynomial.aeval_C _ c
      exact hl.trans hr.symm
    · have hl : (invLocHom.comp (algebraMap ℂ[X] LocX)) X =
          IsLocalization.Away.invSelf (X : ℂ[X]) := invLocHom_X
      have hr : fwd01 (awayToX01 1 0 (by omega) (awayEquiv1.symm X)) =
          IsLocalization.Away.invSelf (X : ℂ[X]) := by
        change IsLocalization.Away.lift x01 ev01_x01_isUnit
          (awayToX01 1 0 (by omega) ((awayChartEquiv 1 0 (by omega)).symm X)).val = _
        rw [awayToX01_symm_X_val 1 0 (by omega)]
        refine away_lift_mk x01 ev01RingHom ev01_x01_isUnit (x0 ^ 2) _ _ ?_
        dsimp only
        rw [h01_ev, h0_ev, mul_comm, IsLocalization.Away.mul_invSelf]
      exact hl.trans hr.symm
  have hring' : (invLocHom.comp (algebraMap ℂ[X] LocX)).comp awayEquiv1.toRingHom =
      awayEquiv01.toRingHom.comp (awayToX01 1 0 (by omega)) := by
    ext z
    have hz := RingHom.congr_fun hpoly (awayEquiv1 z)
    change invLocHom (algebraMap ℂ[X] LocX (awayEquiv1 z)) =
      awayEquiv01 (awayToX01 1 0 (by omega) (awayEquiv1.symm (awayEquiv1 z))) at hz
    rwa [awayEquiv1.symm_apply_apply] at hz
  have hcomp : (invLocSpec ≫ locToA1) ≫ Spec.map (CommRingCat.ofHom awayEquiv1.toRingHom) =
      Spec.map (CommRingCat.ofHom awayEquiv01.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (awayToX01 1 0 (by omega))) := by
    have ha : invLocSpec ≫ locToA1 =
        Spec.map (CommRingCat.ofHom (invLocHom.comp (algebraMap ℂ[X] LocX))) :=
      (Spec.map_comp (CommRingCat.ofHom (algebraMap ℂ[X] LocX))
        (CommRingCat.ofHom invLocHom)).symm
    exact (congrArg (· ≫ Spec.map (CommRingCat.ofHom awayEquiv1.toRingHom)) ha).trans
      ((Spec.map_comp (CommRingCat.ofHom awayEquiv1.toRingHom)
        (CommRingCat.ofHom (invLocHom.comp (algebraMap ℂ[X] LocX)))).symm.trans
        ((congrArg Spec.map (CommRingCat.hom_ext hring')).trans
          (Spec.map_comp (CommRingCat.ofHom (awayToX01 1 0 (by omega)))
            (CommRingCat.ofHom awayEquiv01.toRingHom))))
  exact locToA1_away0_eq_x01.trans
    ((congrArg (Spec.map (CommRingCat.ofHom awayEquiv01.toRingHom) ≫ ·)
      (awayToX01_comp_awayι 1 0 (by omega)).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Proj.awayι grS2 x1 hx1 zero_lt_one) hcomp.symm).trans
          (Category.assoc (invLocSpec ≫ locToA1)
            (Spec.map (CommRingCat.ofHom awayEquiv1.toRingHom))
            (Proj.awayι grS2 x1 hx1 zero_lt_one)))))

private lemma range_locToA1_away0 :
    Set.range (locToA1 ≫ away0).base = ((U0 ⊓ U1 : P1.Opens) : Set P1) := by
  have _ : IsIso (Spec.map (CommRingCat.ofHom awayEquiv01.toRingHom)) :=
    isIso_specMap_equiv awayEquiv01
  rw [locToA1_away0_eq_x01]
  exact (range_comp_of_isIso (Spec.map (CommRingCat.ofHom awayEquiv01.toRingHom)) _).trans
    ((range_comp_of_isIso (Proj.basicOpenIsoSpec grS2 x01 hx01 zero_lt_two).inv
      (Proj.basicOpen grS2 x01).ι).trans
      (Subtype.range_coe.trans (congrArg SetLike.coe (Proj.basicOpen_mul grS2 x0 x1))))

private lemma glueP1 {Z : Scheme.{0}} (f0 f1 : A1 ⟶ Z)
    (h01 : locToA1 ≫ f0 = (invLocSpec ≫ locToA1) ≫ f1) :
    ∃! f : P1 ⟶ Z, away0 ≫ f = f0 ∧ away1 ≫ f = f1 :=
  glueTwo U0 U1 U0_sup_U1 away0 away1 range_away0 range_away1 locToA1 (invLocSpec ≫ locToA1)
    locToA1_away0_eq_away1 range_locToA1_away0 f0 f1 h01

private lemma p1_isProjectiveVariety : IsComplexProjectiveVariety P1 p1 := by
  let _ : GradedRing grS2 := MvPolynomial.gradedAlgebra
  refine ⟨(isIntegral_iff_irreducibleSpace_and_isReduced P1).mpr ⟨?_, ?_⟩,
    1, 𝟙 P1, inferInstance, Category.id_comp p1⟩
  · have _ : IrreducibleSpace A1 := inferInstance
    have hirr0 : IsIrreducible (U0 : Set P1) := by
      rw [← range_away0, ← Set.image_univ]
      exact IsIrreducible.image (IrreducibleSpace.isIrreducible_univ (X := A1))
        away0.base away0.continuous.continuousOn
    have hirr1 : IsIrreducible (U1 : Set P1) := by
      rw [← range_away1, ← Set.image_univ]
      exact IsIrreducible.image (IrreducibleSpace.isIrreducible_univ (X := A1))
        away1.base away1.continuous.continuousOn
    have h01_ne : ((U0 : Set P1) ∩ (U1 : Set P1)).Nonempty := by
      change ((U0 ⊓ U1 : P1.Opens) : Set P1).Nonempty
      rw [← range_locToA1_away0]
      have hp1 : maxPtC 1 ∈ (basicOpenX : Set A1) := fun h =>
        one_ne_zero ((eval_X (x := (1 : ℂ))).symm.trans ((mem_maxPtC_iff 1 X).mp h))
      rw [← range_locToA1] at hp1
      obtain ⟨w, _⟩ := hp1
      exact ⟨(locToA1 ≫ away0).base w, w, rfl⟩
    refine { isPreirreducible_univ := fun O1 O2 hO1 hO2 h1 h2 => ?_
             toNonempty := ⟨h01_ne.some⟩ }
    have hmeet0 : ∀ {O : Set P1}, IsOpen O → (Set.univ ∩ O).Nonempty →
        (O ∩ (U0 : Set P1)).Nonempty := by
      intro O hO ⟨y, _, hyO⟩
      have hy01 : y ∈ (U0 ⊔ U1 : P1.Opens) := by rw [U0_sup_U1]; trivial
      rcases hy01 with hy0 | hy1
      · exact ⟨y, hyO, hy0⟩
      · obtain ⟨z, _, hzO, hz0⟩ :=
          hirr1.2 O (U0 : Set P1) hO U0.2 ⟨y, hy1, hyO⟩
            ⟨h01_ne.some, h01_ne.some_mem.2, h01_ne.some_mem.1⟩
        exact ⟨z, hzO, hz0⟩
    obtain ⟨z1, hz1O, hz1U⟩ := hmeet0 hO1 h1
    obtain ⟨z2, hz2O, hz2U⟩ := hmeet0 hO2 h2
    obtain ⟨z, _, hzO1, hzO2⟩ :=
      hirr0.2 O1 O2 hO1 hO2 ⟨z1, hz1U, hz1O⟩ ⟨z2, hz2U, hz2O⟩
    exact ⟨z, trivial, hzO1, hzO2⟩
  · have _ : ∀ y : P1, _root_.IsReduced (P1.presheaf.stalk y) := by
      change ∀ y : Proj grS2, _root_.IsReduced ((Proj grS2).presheaf.stalk y)
      intro y
      have _ : y.asHomogeneousIdeal.toIdeal.IsPrime := y.isPrime
      let e : ((Proj grS2).presheaf.stalk y) →+*
          HomogeneousLocalization.AtPrime grS2 y.asHomogeneousIdeal.toIdeal :=
        (Proj.stalkIso' grS2 y).toRingHom
      have he_inj : Function.Injective e := (Proj.stalkIso' grS2 y).injective
      refine ⟨fun s ⟨n, hsn⟩ => he_inj ?_⟩
      rw [e.map_zero, HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero]
      have hpow : ((e s).val) ^ n = 0 := by
        have hv : ∀ m : ℕ, ((e s) ^ m).val = ((e s).val) ^ m := fun m => by
          induction m with
          | zero => simp [HomogeneousLocalization.val_one]
          | succ m ih => rw [pow_succ, HomogeneousLocalization.val_mul, ih, pow_succ]
        rw [← hv n, ← e.map_pow, hsn, e.map_zero]
        exact HomogeneousLocalization.val_zero
      have _ : IsDomain (Localization.AtPrime y.asHomogeneousIdeal.toIdeal) :=
        IsLocalization.isDomain_localization
          (le_nonZeroDivisors_of_noZeroDivisors
            (fun h0 : (0 : S2) ∈ y.asHomogeneousIdeal.toIdeal.primeCompl =>
              h0 y.asHomogeneousIdeal.toIdeal.zero_mem))
      exact eq_zero_of_pow_eq_zero hpow
    exact isReduced_of_isReduced_stalk P1

private lemma negLoc_unit :
    IsUnit (((algebraMap ℂ[X] LocX).comp negAlg.toRingHom) X) := by
  change IsUnit (algebraMap ℂ[X] LocX (negAlg X))
  rw [show negAlg X = -X from aeval_X (-X), map_neg]
  exact (IsLocalization.map_units LocX (⟨X, ⟨1, pow_one X⟩⟩ : Submonoid.powers (X : ℂ[X]))).neg

private noncomputable def negLocHom : LocX →+* LocX :=
  IsLocalization.Away.lift (g := (algebraMap ℂ[X] LocX).comp negAlg.toRingHom)
    (X : ℂ[X]) negLoc_unit

private lemma negLoc_comm_alg :
    negLocHom.comp (algebraMap ℂ[X] LocX) = (algebraMap ℂ[X] LocX).comp negAlg.toRingHom :=
  RingHom.ext fun p =>
    away_lift_eq (X : ℂ[X]) ((algebraMap ℂ[X] LocX).comp negAlg.toRingHom) negLoc_unit p

private lemma negLoc_comm_inv : negLocHom.comp invLocHom = invLocHom.comp negLocHom := by
  refine locX_ringHom_ext fun p => RingHom.congr_fun
    (f := (negLocHom.comp invLocHom).comp (algebraMap ℂ[X] LocX))
    (g := (invLocHom.comp negLocHom).comp (algebraMap ℂ[X] LocX))
    (Polynomial.ringHom_ext (fun c => ?_) ?_) p
  · change negLocHom (invLocHom (algebraMap ℂ[X] LocX (C c))) =
      invLocHom (negLocHom (algebraMap ℂ[X] LocX (C c)))
    have hnc : negLocHom (algebraMap ℂ[X] LocX (C c)) = algebraMap ℂ[X] LocX (C c) := by
      exact RingHom.congr_fun negLoc_comm_alg (C c) |> fun h =>
        h.trans (by simp [negAlg])
    rw [invLocHom_C, hnc, invLocHom_C]
  · change negLocHom (invLocHom (algebraMap ℂ[X] LocX X)) =
      invLocHom (negLocHom (algebraMap ℂ[X] LocX X))
    have hX : negLocHom (algebraMap ℂ[X] LocX X) = -algebraMap ℂ[X] LocX X :=
      (RingHom.congr_fun negLoc_comm_alg X).trans
        (by
          change algebraMap ℂ[X] LocX (negAlg X) = _
          rw [show negAlg X = -X from aeval_X (-X), map_neg])
    rw [invLocHom_X, hX, map_neg, invLocHom_X]
    apply (IsLocalization.map_units LocX
      (⟨X, ⟨1, pow_one X⟩⟩ : Submonoid.powers (X : ℂ[X]))).mul_right_cancel
    have hmul : (-algebraMap ℂ[X] LocX X) *
        negLocHom (IsLocalization.Away.invSelf (X : ℂ[X])) = 1 := by
      rw [← hX, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    calc negLocHom (IsLocalization.Away.invSelf (X : ℂ[X])) * algebraMap ℂ[X] LocX X
        = -((-algebraMap ℂ[X] LocX X) * negLocHom (IsLocalization.Away.invSelf (X : ℂ[X]))) := by
          ring
      _ = -1 := by rw [hmul]
      _ = -IsLocalization.Away.invSelf (X : ℂ[X]) * algebraMap ℂ[X] LocX X := by
          rw [neg_mul, mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf]

private lemma sigma1_glue_cond :
    locToA1 ≫ negSpec ≫ away0 = (invLocSpec ≫ locToA1) ≫ negSpec ≫ away1 := by
  have hloc : locToA1 ≫ negSpec = Spec.map (CommRingCat.ofHom negLocHom) ≫ locToA1 := by
    dsimp only [locToA1, negSpec]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      negLoc_comm_alg]
  have hinv : Spec.map (CommRingCat.ofHom negLocHom) ≫ invLocSpec =
      invLocSpec ≫ Spec.map (CommRingCat.ofHom negLocHom) := by
    dsimp only [invLocSpec]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ← negLoc_comm_inv]
  calc locToA1 ≫ negSpec ≫ away0
      = (Spec.map (CommRingCat.ofHom negLocHom) ≫ invLocSpec) ≫ locToA1 ≫ away1 := by
        rw [← Category.assoc, hloc, Category.assoc, locToA1_away0_eq_away1]; simp [Category.assoc]
    _ = invLocSpec ≫ (Spec.map (CommRingCat.ofHom negLocHom) ≫ locToA1) ≫ away1 := by
        rw [hinv]; simp [Category.assoc]
    _ = (invLocSpec ≫ locToA1) ≫ negSpec ≫ away1 := by
        rw [← hloc]; simp [Category.assoc]

private noncomputable def sigma1Hom : P1 ⟶ P1 :=
  Classical.choose (glueP1 (negSpec ≫ away0) (negSpec ≫ away1) sigma1_glue_cond)

private lemma away0_sigma1 : away0 ≫ sigma1Hom = negSpec ≫ away0 :=
  (Classical.choose_spec (glueP1 (negSpec ≫ away0) (negSpec ≫ away1) sigma1_glue_cond)).1.1

private lemma away1_sigma1 : away1 ≫ sigma1Hom = negSpec ≫ away1 :=
  (Classical.choose_spec (glueP1 (negSpec ≫ away0) (negSpec ≫ away1) sigma1_glue_cond)).1.2

private lemma p1_hom_ext {Z : Scheme.{0}} {f g : P1 ⟶ Z}
    (h0 : away0 ≫ f = away0 ≫ g) (h1 : away1 ≫ f = away1 ≫ g) : f = g := by
  have hcompat : locToA1 ≫ away0 ≫ g = (invLocSpec ≫ locToA1) ≫ away1 ≫ g := by
    rw [← Category.assoc, locToA1_away0_eq_away1, Category.assoc]
  obtain ⟨_, _, huniq⟩ := glueP1 (away0 ≫ g) (away1 ≫ g) hcompat
  exact (huniq f ⟨h0, h1⟩).trans (huniq g ⟨rfl, rfl⟩).symm

private lemma sigma1_comp_p1 : sigma1Hom ≫ p1 = p1 :=
  p1_hom_ext
    (by rw [← Category.assoc, away0_sigma1, Category.assoc, away0_comp_p1, negSpec_comp_p])
    (by rw [← Category.assoc, away1_sigma1, Category.assoc, away1_comp_p1, negSpec_comp_p])

private lemma sigma1_comp_self : sigma1Hom ≫ sigma1Hom = 𝟙 P1 := by
  refine p1_hom_ext ?_ ?_
  · rw [← Category.assoc, away0_sigma1, Category.assoc, away0_sigma1, ← Category.assoc,
      negSpec_comp_negSpec, Category.id_comp, Category.comp_id]
  · rw [← Category.assoc, away1_sigma1, Category.assoc, away1_sigma1, ← Category.assoc,
      negSpec_comp_negSpec, Category.id_comp, Category.comp_id]

private noncomputable def p1Action : SchemeGroupAction (Multiplicative (ZMod 2)) p1 where
  act g := if g.toAdd = 0 then ⟨𝟙 P1, Category.id_comp p1⟩ else ⟨sigma1Hom, sigma1_comp_p1⟩
  act_one := by
    have h0 : (1 : Multiplicative (ZMod 2)).toAdd = 0 := rfl
    simp [h0]
  act_mul σ τ := by
    have hmul : ∀ a b : ZMod 2,
        (if a + b = 0 then (⟨𝟙 P1, Category.id_comp p1⟩ : CMorphism p1 p1)
          else ⟨sigma1Hom, sigma1_comp_p1⟩).1 =
        (if b = 0 then (⟨𝟙 P1, Category.id_comp p1⟩ : CMorphism p1 p1)
          else ⟨sigma1Hom, sigma1_comp_p1⟩).1 ≫
        (if a = 0 then (⟨𝟙 P1, Category.id_comp p1⟩ : CMorphism p1 p1)
          else ⟨sigma1Hom, sigma1_comp_p1⟩).1 := by
      intro a b
      fin_cases a <;> fin_cases b
      · exact (Category.id_comp (𝟙 P1)).symm
      · exact (Category.comp_id sigma1Hom).symm
      · exact (Category.id_comp sigma1Hom).symm
      · exact sigma1_comp_self.symm
    exact hmul σ.toAdd τ.toAdd

private lemma sqLoc_unit :
    IsUnit (((algebraMap ℂ[X] LocX).comp sqAlg.toRingHom) X) := by
  change IsUnit (algebraMap ℂ[X] LocX (sqAlg X))
  rw [show sqAlg X = X ^ 2 from aeval_X (X ^ 2), map_pow]
  exact (IsLocalization.map_units LocX (⟨X, ⟨1, pow_one X⟩⟩ : Submonoid.powers (X : ℂ[X]))).pow 2

private noncomputable def sqLocHom : LocX →+* LocX :=
  IsLocalization.Away.lift (g := (algebraMap ℂ[X] LocX).comp sqAlg.toRingHom) (X : ℂ[X]) sqLoc_unit

private lemma sqLoc_comm_alg :
    sqLocHom.comp (algebraMap ℂ[X] LocX) = (algebraMap ℂ[X] LocX).comp sqAlg.toRingHom :=
  RingHom.ext fun p =>
    away_lift_eq (X : ℂ[X]) ((algebraMap ℂ[X] LocX).comp sqAlg.toRingHom) sqLoc_unit p

private lemma sqLoc_comm_inv : sqLocHom.comp invLocHom = invLocHom.comp sqLocHom := by
  refine locX_ringHom_ext fun p => RingHom.congr_fun
    (f := (sqLocHom.comp invLocHom).comp (algebraMap ℂ[X] LocX))
    (g := (invLocHom.comp sqLocHom).comp (algebraMap ℂ[X] LocX))
    (Polynomial.ringHom_ext (fun c => ?_) ?_) p
  · change sqLocHom (invLocHom (algebraMap ℂ[X] LocX (C c))) =
      invLocHom (sqLocHom (algebraMap ℂ[X] LocX (C c)))
    have hsc : sqLocHom (algebraMap ℂ[X] LocX (C c)) = algebraMap ℂ[X] LocX (C c) :=
      (RingHom.congr_fun sqLoc_comm_alg (C c)).trans
        (by simp [sqAlg])
    rw [invLocHom_C, hsc, invLocHom_C]
  · change sqLocHom (invLocHom (algebraMap ℂ[X] LocX X)) =
      invLocHom (sqLocHom (algebraMap ℂ[X] LocX X))
    have hX : sqLocHom (algebraMap ℂ[X] LocX X) = (algebraMap ℂ[X] LocX X) ^ 2 :=
      (RingHom.congr_fun sqLoc_comm_alg X).trans (by
        change algebraMap ℂ[X] LocX (sqAlg X) = _
        rw [show sqAlg X = X ^ 2 from aeval_X (X ^ 2), map_pow])
    rw [invLocHom_X, hX, map_pow, invLocHom_X]
    apply ((IsLocalization.map_units LocX
      (⟨X, ⟨1, pow_one X⟩⟩ : Submonoid.powers (X : ℂ[X]))).pow 2).mul_right_cancel
    rw [← hX, mul_comm _ (sqLocHom _), ← map_mul, IsLocalization.Away.mul_invSelf, map_one, hX,
      ← mul_pow, mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf, one_pow]

private lemma pi1_glue_cond :
    locToA1 ≫ sqSpec ≫ away0 = (invLocSpec ≫ locToA1) ≫ sqSpec ≫ away1 := by
  have hloc : locToA1 ≫ sqSpec = Spec.map (CommRingCat.ofHom sqLocHom) ≫ locToA1 := by
    dsimp only [locToA1, sqSpec]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      sqLoc_comm_alg]
  have hinv : Spec.map (CommRingCat.ofHom sqLocHom) ≫ invLocSpec =
      invLocSpec ≫ Spec.map (CommRingCat.ofHom sqLocHom) := by
    dsimp only [invLocSpec]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ← sqLoc_comm_inv]
  calc locToA1 ≫ sqSpec ≫ away0
      = (Spec.map (CommRingCat.ofHom sqLocHom) ≫ invLocSpec) ≫ locToA1 ≫ away1 := by
        rw [← Category.assoc, hloc, Category.assoc, locToA1_away0_eq_away1]; simp [Category.assoc]
    _ = invLocSpec ≫ (Spec.map (CommRingCat.ofHom sqLocHom) ≫ locToA1) ≫ away1 := by
        rw [hinv]; simp [Category.assoc]
    _ = (invLocSpec ≫ locToA1) ≫ sqSpec ≫ away1 := by
        rw [← hloc]; simp [Category.assoc]

private noncomputable def pi1Hom : P1 ⟶ P1 :=
  Classical.choose (glueP1 (sqSpec ≫ away0) (sqSpec ≫ away1) pi1_glue_cond)

private lemma away0_pi1 : away0 ≫ pi1Hom = sqSpec ≫ away0 :=
  (Classical.choose_spec (glueP1 (sqSpec ≫ away0) (sqSpec ≫ away1) pi1_glue_cond)).1.1

private lemma away1_pi1 : away1 ≫ pi1Hom = sqSpec ≫ away1 :=
  (Classical.choose_spec (glueP1 (sqSpec ≫ away0) (sqSpec ≫ away1) pi1_glue_cond)).1.2

private lemma pi1_comp_p1 : pi1Hom ≫ p1 = p1 :=
  p1_hom_ext
    (by rw [← Category.assoc, away0_pi1, Category.assoc, away0_comp_p1, sqSpec_comp_p])
    (by rw [← Category.assoc, away1_pi1, Category.assoc, away1_comp_p1, sqSpec_comp_p])

private noncomputable def pi1 : CMorphism p1 p1 := ⟨pi1Hom, pi1_comp_p1⟩

private lemma sigma1_comp_pi1 : sigma1Hom ≫ pi1Hom = pi1Hom := by
  refine p1_hom_ext ?_ ?_
  · rw [← Category.assoc, away0_sigma1, Category.assoc, away0_pi1, ← Category.assoc,
      negSpec_comp_sqSpec]
  · rw [← Category.assoc, away1_sigma1, Category.assoc, away1_pi1, ← Category.assoc,
      negSpec_comp_sqSpec]

private lemma pi1_isCategoricalQuotient : IsCategoricalQuotient p1Action pi1 := by
  refine ⟨fun σ => ?_, fun Z pZ φ hφ => ?_⟩
  · change (if σ.toAdd = 0 then (⟨𝟙 P1, Category.id_comp p1⟩ : CMorphism p1 p1)
        else ⟨sigma1Hom, sigma1_comp_p1⟩).1 ≫ pi1Hom = pi1Hom
    by_cases h0 : σ.toAdd = 0
    · rw [if_pos h0]; exact Category.id_comp pi1Hom
    · rw [if_neg h0]; exact sigma1_comp_pi1
  · have hσφ : sigma1Hom ≫ φ.1 = φ.1 := by
      have h1 := hφ (Multiplicative.ofAdd (1 : ZMod 2))
      simpa [p1Action] using h1
    have h0inv : negSpec ≫ (away0 ≫ φ.1) = away0 ≫ φ.1 := by
      rw [← Category.assoc, ← away0_sigma1, Category.assoc, hσφ]
    have h1inv : negSpec ≫ (away1 ≫ φ.1) = away1 ≫ φ.1 := by
      rw [← Category.assoc, ← away1_sigma1, Category.assoc, hσφ]
    obtain ⟨ψ0, hψ0, hψ0u⟩ := affine_quotient_desc (away0 ≫ φ.1) h0inv
    obtain ⟨ψ1, hψ1, hψ1u⟩ := affine_quotient_desc (away1 ≫ φ.1) h1inv
    have h01 : locToA1 ≫ ψ0 = (invLocSpec ≫ locToA1) ≫ ψ1 := by
      let eLoc : (basicOpenX : Scheme.{0}) ≅ Spec (CommRingCat.of LocX) :=
        IsOpenImmersion.isoOfRangeEq basicOpenX.ι locToA1 (by simp [range_locToA1])
      have heLoc : eLoc.hom ≫ locToA1 = basicOpenX.ι :=
        IsOpenImmersion.isoOfRangeEq_hom_fac basicOpenX.ι locToA1 _
      have hsqL : locToA1 ≫ sqSpec = Spec.map (CommRingCat.ofHom sqLocHom) ≫ locToA1 := by
        dsimp only [locToA1, sqSpec]
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
          sqLoc_comm_alg]
      have hinvL : Spec.map (CommRingCat.ofHom sqLocHom) ≫ invLocSpec =
          invLocSpec ≫ Spec.map (CommRingCat.ofHom sqLocHom) := by
        dsimp only [invLocSpec]
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
          sqLoc_comm_inv]
      have hres : sqSpec.resLE basicOpenX basicOpenX basicOpen_X_le_preimage ≫ eLoc.hom =
          eLoc.hom ≫ Spec.map (CommRingCat.ofHom sqLocHom) := by
        rw [← cancel_mono locToA1, Category.assoc, Category.assoc, heLoc, ← hsqL,
          ← Category.assoc, heLoc, Scheme.Hom.resLE_comp_ι]
      rw [← cancel_epi eLoc.hom]
      apply sqSpec_basicOpen_X_epi
      exact
        (by rw [← Category.assoc, hres]; simp only [Category.assoc] :
          sqSpec.resLE basicOpenX basicOpenX basicOpen_X_le_preimage ≫ eLoc.hom ≫ locToA1 ≫ ψ0 =
            eLoc.hom ≫ (Spec.map (CommRingCat.ofHom sqLocHom) ≫ locToA1) ≫ ψ0).trans
        ((congrArg (eLoc.hom ≫ ·) (by
          calc (Spec.map (CommRingCat.ofHom sqLocHom) ≫ locToA1) ≫ ψ0
              = locToA1 ≫ sqSpec ≫ ψ0 := by rw [← hsqL, Category.assoc]
            _ = (locToA1 ≫ away0) ≫ φ.1 := by rw [hψ0, Category.assoc]
            _ = invLocSpec ≫ locToA1 ≫ away1 ≫ φ.1 := by
                rw [locToA1_away0_eq_away1]; simp only [Category.assoc]
            _ = invLocSpec ≫ (locToA1 ≫ sqSpec) ≫ ψ1 := by rw [← hψ1, Category.assoc locToA1]
            _ = (invLocSpec ≫ Spec.map (CommRingCat.ofHom sqLocHom)) ≫ locToA1 ≫ ψ1 := by
                rw [hsqL]; simp only [Category.assoc])).trans
        (by
          rw [← hinvL]
          calc eLoc.hom ≫ (Spec.map (CommRingCat.ofHom sqLocHom) ≫ invLocSpec) ≫ locToA1 ≫ ψ1
              = (eLoc.hom ≫ Spec.map (CommRingCat.ofHom sqLocHom)) ≫
                  (invLocSpec ≫ locToA1) ≫ ψ1 := by simp only [Category.assoc]
            _ = sqSpec.resLE basicOpenX basicOpenX basicOpen_X_le_preimage ≫
                  eLoc.hom ≫ (invLocSpec ≫ locToA1) ≫ ψ1 := by rw [← hres, Category.assoc]))
    obtain ⟨ψh, ⟨h0, h1⟩, _⟩ := glueP1 ψ0 ψ1 h01
    have hcomp : pi1Hom ≫ ψh = φ.1 := by
      refine p1_hom_ext ?_ ?_
      · rw [← Category.assoc, away0_pi1, Category.assoc, h0, hψ0]
      · rw [← Category.assoc, away1_pi1, Category.assoc, h1, hψ1]
    have hψp : ψh ≫ pZ = p1 := by
      obtain ⟨_, _, hu⟩ := affine_quotient_desc a1ToSpecC negSpec_comp_p
      refine p1_hom_ext ?_ ?_
      · rw [← Category.assoc, h0, away0_comp_p1]
        have h0p : sqSpec ≫ ψ0 ≫ pZ = a1ToSpecC := by
          rw [← Category.assoc, hψ0, Category.assoc, φ.2, away0_comp_p1]
        exact (hu (ψ0 ≫ pZ) h0p).trans (hu a1ToSpecC sqSpec_comp_p).symm
      · rw [← Category.assoc, h1, away1_comp_p1]
        have h1p : sqSpec ≫ ψ1 ≫ pZ = a1ToSpecC := by
          rw [← Category.assoc, hψ1, Category.assoc, φ.2, away1_comp_p1]
        exact (hu (ψ1 ≫ pZ) h1p).trans (hu a1ToSpecC sqSpec_comp_p).symm
    refine ⟨⟨ψh, hψp⟩, hcomp, fun ψ' hψ' => Subtype.ext ?_⟩
    have hψ'' : pi1Hom ≫ ψ'.1 = φ.1 := hψ'
    refine p1_hom_ext ?_ ?_
    · rw [h0]; exact hψ0u (away0 ≫ ψ'.1)
        (show sqSpec ≫ away0 ≫ ψ'.1 = away0 ≫ φ.1 by
          rw [← Category.assoc, ← away0_pi1, Category.assoc, hψ''])
    · rw [h1]; exact hψ1u (away1 ≫ ψ'.1)
        (show sqSpec ≫ away1 ≫ ψ'.1 = away1 ≫ φ.1 by
          rw [← Category.assoc, ← away1_pi1, Category.assoc, hψ''])

private lemma away1_mem_U0_iff (q : A1) : away1.base q ∈ U0 ↔ q ∈ basicOpenX := by
  constructor
  · intro hq0
    have hq01 : away1.base q ∈ ((U0 ⊓ U1 : P1.Opens) : Set P1) :=
      ⟨hq0, by rw [← range_away1]; exact ⟨q, rfl⟩⟩
    rw [← range_locToA1_away0, locToA1_away0_eq_away1] at hq01
    obtain ⟨w, hw⟩ := hq01
    have hqw : (invLocSpec ≫ locToA1).base w = q :=
      away1.isOpenEmbedding.injective hw
    change q ∈ (basicOpenX : Set A1)
    rw [← range_locToA1, ← hqw]
    exact ⟨invLocSpec.base w, rfl⟩
  · intro hqX
    change q ∈ (basicOpenX : Set A1) at hqX
    rw [← range_locToA1] at hqX
    obtain ⟨w, rfl⟩ := hqX
    have hw : (invLocSpec ≫ invLocSpec ≫ locToA1 ≫ away1).base w = (locToA1 ≫ away1).base w := by
      rw [← Category.assoc invLocSpec, invLocSpec_comp_self, Category.id_comp]
    have hmem : ((invLocSpec ≫ locToA1) ≫ away1).base (invLocSpec.base w) ∈
        ((U0 ⊓ U1 : P1.Opens) : Set P1) := by
      rw [← locToA1_away0_eq_away1, ← range_locToA1_away0]
      exact ⟨invLocSpec.base w, rfl⟩
    have heq : ((invLocSpec ≫ locToA1) ≫ away1).base (invLocSpec.base w) =
        away1.base (locToA1.base w) := hw
    rw [heq] at hmem
    exact hmem.1

private lemma pi1_preimage_U0 : pi1Hom ⁻¹ᵁ U0 = U0 := by
  ext y
  have hy01 : y ∈ (U0 ⊔ U1 : P1.Opens) := by rw [U0_sup_U1]; trivial
  rcases hy01 with hy0 | hy1
  · have hyr : y ∈ Set.range away0.base := by rw [range_away0]; exact hy0
    obtain ⟨q, rfl⟩ := hyr
    refine ⟨fun _ => hy0, fun _ => ?_⟩
    change (away0 ≫ pi1Hom).base q ∈ U0
    rw [away0_pi1, show (q : A1) = q from rfl]
    change (sqSpec ≫ away0).base q ∈ (U0 : Set P1)
    rw [← range_away0]
    exact ⟨sqSpec.base q, rfl⟩
  · have hyr : y ∈ Set.range away1.base := by rw [range_away1]; exact hy1
    obtain ⟨q, rfl⟩ := hyr
    change (away1 ≫ pi1Hom).base q ∈ U0 ↔ away1.base q ∈ U0
    rw [away1_pi1]
    change away1.base (sqSpec.base q) ∈ U0 ↔ away1.base q ∈ U0
    rw [away1_mem_U0_iff, away1_mem_U0_iff]
    change X ∉ (sqSpec.base q).asIdeal ↔ X ∉ q.asIdeal
    change sqAlg X ∉ q.asIdeal ↔ X ∉ q.asIdeal
    rw [show sqAlg X = X * X by rw [show sqAlg X = X ^ 2 from aeval_X (X ^ 2), sq]]
    exact ⟨fun h hX => h (Ideal.mul_mem_left q.asIdeal X hX),
      fun h h2 => h ((q.isPrime.mul_mem_iff_mem_or_mem.mp h2).elim id id)⟩

/-! #### Translation family `gc (c : ℂ) : P1 ⟶ P1`, `[x₀ : x₁] ↦ [x₀ : x₁ - c x₀]` -/

private noncomputable def shiftAlg (c : ℂ) : ℂ[X] →ₐ[ℂ] ℂ[X] :=
  Polynomial.aeval (X - C c)

private noncomputable def shiftSpec (c : ℂ) : A1 ⟶ A1 :=
  Spec.map (CommRingCat.ofHom (shiftAlg c).toRingHom)

private noncomputable def denomPoly (c : ℂ) : ℂ[X] := 1 - C c * X

private noncomputable abbrev LocD (c : ℂ) : Type := Localization.Away (denomPoly c)

private noncomputable abbrev LocDX (c : ℂ) : Type := Localization.Away (denomPoly c * X)

private noncomputable def locDToA1 (c : ℂ) : Spec (CommRingCat.of (LocD c)) ⟶ A1 :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] (LocD c)))

private noncomputable local instance instOpenLocD (c : ℂ) : IsOpenImmersion (locDToA1 c) :=
  IsOpenImmersion.of_isLocalization (denomPoly c)

private noncomputable def g1D (c : ℂ) : ℂ[X] →+* LocD c :=
  Polynomial.eval₂RingHom ((algebraMap ℂ[X] (LocD c)).comp Polynomial.C)
    (algebraMap ℂ[X] (LocD c) X * IsLocalization.Away.invSelf (S := LocD c) (denomPoly c))

private noncomputable def g1X (c : ℂ) : ℂ[X] →+* LocX :=
  Polynomial.eval₂RingHom ((algebraMap ℂ[X] LocX).comp Polynomial.C)
    (IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X]) - algebraMap ℂ[X] LocX (C c))

private lemma exists_f1Shift (c : ℂ) :
    ∃ f : A1 ⟶ P1,
      locDToA1 c ≫ f = Spec.map (CommRingCat.ofHom (g1D c)) ≫ away1 ∧
      locToA1 ≫ f = Spec.map (CommRingCat.ofHom (g1X c)) ≫ away0 := by
  let VD : A1.Opens := PrimeSpectrum.basicOpen (denomPoly c)
  have hcov : VD ⊔ basicOpenX = ⊤ := by
    refine top_le_iff.mp fun q _ => ?_
    by_contra hq
    have h1 : denomPoly c ∈ q.asIdeal := by by_contra h; exact hq (Or.inl h)
    have h2 : (X : ℂ[X]) ∈ q.asIdeal := by by_contra h; exact hq (Or.inr h)
    have hone : (1 : ℂ[X]) ∈ q.asIdeal := by
      have hsum := q.asIdeal.add_mem h1 (q.asIdeal.mul_mem_left (C c) h2)
      simpa [denomPoly] using hsum
    exact q.isPrime.ne_top ((Ideal.eq_top_iff_one q.asIdeal).mpr hone)
  have hDunit : IsUnit (algebraMap ℂ[X] (LocDX c) (denomPoly c)) :=
    IsUnit.of_mul_eq_one (algebraMap ℂ[X] (LocDX c) X *
      IsLocalization.Away.invSelf (S := LocDX c) (denomPoly c * X))
      (by rw [← mul_assoc, ← map_mul, IsLocalization.Away.mul_invSelf])
  let rD : LocD c →+* LocDX c := IsLocalization.Away.lift (denomPoly c) hDunit
  have hrD : ∀ p : ℂ[X], rD (algebraMap ℂ[X] (LocD c) p) = algebraMap ℂ[X] (LocDX c) p :=
    fun p => away_lift_eq (denomPoly c) (algebraMap ℂ[X] (LocDX c)) hDunit p
  have hXunit : IsUnit (algebraMap ℂ[X] (LocDX c) X) := by
    refine IsUnit.of_mul_eq_one
      (algebraMap ℂ[X] (LocDX c) (denomPoly c) *
        IsLocalization.Away.invSelf (S := LocDX c) (denomPoly c * X)) ?_
    rw [← mul_assoc, ← map_mul, mul_comm X (denomPoly c), IsLocalization.Away.mul_invSelf]
  let rX : LocX →+* LocDX c := IsLocalization.Away.lift (X : ℂ[X]) hXunit
  have hrX : ∀ p : ℂ[X], rX (algebraMap ℂ[X] LocX p) = algebraMap ℂ[X] (LocDX c) p :=
    fun p => away_lift_eq (X : ℂ[X]) (algebraMap ℂ[X] (LocDX c)) hXunit p
  let j01 : Spec (CommRingCat.of (LocDX c)) ⟶ Spec (CommRingCat.of (LocD c)) :=
    Spec.map (CommRingCat.ofHom rD)
  let k01 : Spec (CommRingCat.of (LocDX c)) ⟶ Spec (CommRingCat.of LocX) :=
    Spec.map (CommRingCat.ofHom rX)
  have hjk : j01 ≫ locDToA1 c = k01 ≫ locToA1 := by
    dsimp only [j01, k01, locDToA1, locToA1]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun k => Spec.map (CommRingCat.ofHom k))
      (RingHom.ext fun p => (hrD p).trans (hrX p).symm)
  have hj01_eq : j01 ≫ locDToA1 c =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] (LocDX c))) := by
    dsimp only [j01, locDToA1]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun k => Spec.map (CommRingCat.ofHom k)) (RingHom.ext hrD)
  have _ : IsOpenImmersion (j01 ≫ locDToA1 c) := by
    rw [hj01_eq]; exact IsOpenImmersion.of_isLocalization (denomPoly c * X)
  have _ : IsOpenImmersion j01 := IsOpenImmersion.of_comp j01 (locDToA1 c)
  have hr01 : Set.range (j01 ≫ locDToA1 c).base = ((VD ⊓ basicOpenX : A1.Opens) : Set A1) := by
    rw [hj01_eq]
    exact (PrimeSpectrum.localization_away_comap_range (LocDX c) (denomPoly c * X)).trans
      (congrArg SetLike.coe (PrimeSpectrum.basicOpen_mul (denomPoly c) X))
  have h01 : j01 ≫ Spec.map (CommRingCat.ofHom (g1D c)) ≫ away1 =
      k01 ≫ Spec.map (CommRingCat.ofHom (g1X c)) ≫ away0 := by
    let u : LocDX c := rD (algebraMap ℂ[X] (LocD c) X *
      IsLocalization.Away.invSelf (S := LocD c) (denomPoly c))
    let v : LocDX c := rX (IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X]) -
      algebraMap ℂ[X] LocX (C c))
    have huv : u * v = 1 := by
      have hv_mul : v * algebraMap ℂ[X] (LocDX c) X = algebraMap ℂ[X] (LocDX c) (denomPoly c) := by
        dsimp only [v]
        rw [map_sub, sub_mul, hrX (C c), ← map_mul]
        have h1 :
            rX (IsLocalization.Away.invSelf (X : ℂ[X])) * algebraMap ℂ[X] (LocDX c) X = 1 := by
          have hm : algebraMap ℂ[X] LocX X *
              IsLocalization.Away.invSelf (S := LocX) (X : ℂ[X]) = 1 :=
            IsLocalization.Away.mul_invSelf (X : ℂ[X])
          rw [← hrX X, mul_comm, ← map_mul, hm, map_one]
        rw [h1]; change 1 - algebraMap ℂ[X] (LocDX c) (C c * X) =
          algebraMap ℂ[X] (LocDX c) (1 - C c * X)
        rw [map_sub, map_one]
      have hu_mul : u * algebraMap ℂ[X] (LocDX c) (denomPoly c) = algebraMap ℂ[X] (LocDX c) X := by
        dsimp only [u]
        rw [← hrD (denomPoly c), ← map_mul, mul_assoc, mul_comm (IsLocalization.Away.invSelf _),
          IsLocalization.Away.mul_invSelf, mul_one, hrD X]
      apply hXunit.mul_right_cancel
      rw [mul_assoc, hv_mul, hu_mul, one_mul]
    have hv_unit : IsUnit v := IsUnit.of_mul_eq_one u (mul_comm v u ▸ huv)
    have hvg : IsUnit ((rX.comp (g1X c)) X) := by
      change IsUnit (rX (g1X c X)); rw [show g1X c X = _ from eval₂_X _ _]; exact hv_unit
    let ϕ : LocX →+* LocDX c := IsLocalization.Away.lift (g := rX.comp (g1X c)) (X : ℂ[X]) hvg
    have hk_eq : k01 ≫ Spec.map (CommRingCat.ofHom (g1X c)) =
        Spec.map (CommRingCat.ofHom ϕ) ≫ locToA1 := by
      dsimp only [k01, locToA1]
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun k => Spec.map (CommRingCat.ofHom k))
        (RingHom.ext fun p => (away_lift_eq (X : ℂ[X]) (rX.comp (g1X c)) hvg p).symm)
    have hj_eq : j01 ≫ Spec.map (CommRingCat.ofHom (g1D c)) =
        Spec.map (CommRingCat.ofHom ϕ) ≫ invLocSpec ≫ locToA1 := by
      dsimp only [j01, invLocSpec, locToA1]
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      refine Polynomial.ringHom_ext (fun z => ?_) ?_
      · change rD (g1D c (C z)) = ϕ (invLocHom (algebraMap ℂ[X] LocX (C z)))
        rw [invLocHom_C, show ϕ (algebraMap ℂ[X] LocX (C z)) = rX (g1X c (C z)) from
          away_lift_eq (X : ℂ[X]) (rX.comp (g1X c)) hvg (C z),
          show g1D c (C z) = algebraMap ℂ[X] (LocD c) (C z) from eval₂_C _ _,
          show g1X c (C z) = algebraMap ℂ[X] LocX (C z) from eval₂_C _ _, hrD, hrX]
      · change rD (g1D c X) = ϕ (invLocHom (algebraMap ℂ[X] LocX X))
        rw [invLocHom_X, show rD (g1D c X) = u from congrArg rD (eval₂_X _ _)]
        apply hv_unit.mul_right_cancel
        have hϕv : ϕ (algebraMap ℂ[X] LocX X) = v :=
          (away_lift_eq (X : ℂ[X]) (rX.comp (g1X c)) hvg X).trans
            (congrArg rX (eval₂_X _ _))
        rw [huv, ← hϕv, mul_comm _ (ϕ _), ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    calc j01 ≫ Spec.map (CommRingCat.ofHom (g1D c)) ≫ away1
        = Spec.map (CommRingCat.ofHom ϕ) ≫ (invLocSpec ≫ locToA1) ≫ away1 := by
          rw [← Category.assoc j01, hj_eq]; simp only [Category.assoc]
      _ = (Spec.map (CommRingCat.ofHom ϕ) ≫ locToA1) ≫ away0 := by
          rw [← locToA1_away0_eq_away1, Category.assoc]
      _ = k01 ≫ Spec.map (CommRingCat.ofHom (g1X c)) ≫ away0 := by
          rw [← hk_eq, Category.assoc]
  obtain ⟨f, hf, _⟩ := glueTwo VD basicOpenX hcov (locDToA1 c) locToA1
    (PrimeSpectrum.localization_away_comap_range (LocD c) (denomPoly c)) range_locToA1
    j01 k01 hjk hr01 (Spec.map (CommRingCat.ofHom (g1D c)) ≫ away1)
    (Spec.map (CommRingCat.ofHom (g1X c)) ≫ away0) h01
  exact ⟨f, hf⟩

private noncomputable def f1Shift (c : ℂ) : A1 ⟶ P1 :=
  Classical.choose (exists_f1Shift c)

private lemma locD_f1Shift (c : ℂ) :
    locDToA1 c ≫ f1Shift c = Spec.map (CommRingCat.ofHom (g1D c)) ≫ away1 :=
  (Classical.choose_spec (exists_f1Shift c)).1

private lemma locX_f1Shift (c : ℂ) :
    locToA1 ≫ f1Shift c = Spec.map (CommRingCat.ofHom (g1X c)) ≫ away0 :=
  (Classical.choose_spec (exists_f1Shift c)).2

private lemma gc_glue_cond (c : ℂ) :
    locToA1 ≫ shiftSpec c ≫ away0 = (invLocSpec ≫ locToA1) ≫ f1Shift c := by
  rw [Category.assoc invLocSpec, locX_f1Shift, ← Category.assoc, ← Category.assoc]
  congr 1
  dsimp only [locToA1, shiftSpec, invLocSpec]
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine Polynomial.ringHom_ext (fun z => ?_) ?_
  · simp [shiftAlg, g1X, invLocHom, invPolyToLocX]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, shiftAlg,
      aeval_X, g1X, coe_eval₂RingHom, eval₂_X, map_sub, invLocHom_inv, invLocHom_C]

private noncomputable def gcHom (c : ℂ) : P1 ⟶ P1 :=
  Classical.choose (glueP1 (shiftSpec c ≫ away0) (f1Shift c) (gc_glue_cond c))

private lemma away0_gc (c : ℂ) : away0 ≫ gcHom c = shiftSpec c ≫ away0 :=
  (Classical.choose_spec (glueP1 (shiftSpec c ≫ away0) (f1Shift c) (gc_glue_cond c))).1.1

private lemma away1_gc (c : ℂ) : away1 ≫ gcHom c = f1Shift c :=
  (Classical.choose_spec (glueP1 (shiftSpec c ≫ away0) (f1Shift c) (gc_glue_cond c))).1.2

private lemma a1_hom_ext_of_loc {Z : Scheme.{0}} (c : ℂ) {f g : A1 ⟶ Z}
    (hD : locDToA1 c ≫ f = locDToA1 c ≫ g) (hX : locToA1 ≫ f = locToA1 ≫ g) : f = g := by
  let VD : A1.Opens := PrimeSpectrum.basicOpen (denomPoly c)
  have hcov : VD ⊔ basicOpenX = ⊤ := by
    refine top_le_iff.mp fun q _ => ?_
    by_contra hq
    have h1 : denomPoly c ∈ q.asIdeal := by by_contra h; exact hq (Or.inl h)
    have h2 : (X : ℂ[X]) ∈ q.asIdeal := by by_contra h; exact hq (Or.inr h)
    exact q.isPrime.ne_top ((Ideal.eq_top_iff_one q.asIdeal).mpr
      (by simpa [denomPoly] using q.asIdeal.add_mem h1 (q.asIdeal.mul_mem_left (C c) h2)))
  have hDunit : IsUnit (algebraMap ℂ[X] (LocDX c) (denomPoly c)) :=
    IsUnit.of_mul_eq_one (algebraMap ℂ[X] (LocDX c) X *
      IsLocalization.Away.invSelf (S := LocDX c) (denomPoly c * X))
      (by rw [← mul_assoc, ← map_mul, IsLocalization.Away.mul_invSelf])
  let rD : LocD c →+* LocDX c := IsLocalization.Away.lift (denomPoly c) hDunit
  have hXunit : IsUnit (algebraMap ℂ[X] (LocDX c) X) :=
    IsUnit.of_mul_eq_one (algebraMap ℂ[X] (LocDX c) (denomPoly c) *
      IsLocalization.Away.invSelf (S := LocDX c) (denomPoly c * X))
      (by rw [← mul_assoc, ← map_mul, mul_comm X, IsLocalization.Away.mul_invSelf])
  let rX : LocX →+* LocDX c := IsLocalization.Away.lift (X : ℂ[X]) hXunit
  let j01 : Spec (CommRingCat.of (LocDX c)) ⟶ Spec (CommRingCat.of (LocD c)) :=
    Spec.map (CommRingCat.ofHom rD)
  let k01 : Spec (CommRingCat.of (LocDX c)) ⟶ Spec (CommRingCat.of LocX) :=
    Spec.map (CommRingCat.ofHom rX)
  have hjk : j01 ≫ locDToA1 c = k01 ≫ locToA1 := by
    dsimp only [j01, k01, locDToA1, locToA1]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun k => Spec.map (CommRingCat.ofHom k))
      (RingHom.ext fun p => (away_lift_eq (denomPoly c) (algebraMap ℂ[X] (LocDX c)) hDunit p).trans
        (away_lift_eq (X : ℂ[X]) (algebraMap ℂ[X] (LocDX c)) hXunit p).symm)
  have hj01_eq : j01 ≫ locDToA1 c = Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] (LocDX c))) := by
    dsimp only [j01, locDToA1]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun k => Spec.map (CommRingCat.ofHom k))
      (RingHom.ext fun p => away_lift_eq (denomPoly c) (algebraMap ℂ[X] (LocDX c)) hDunit p)
  have _ : IsOpenImmersion (j01 ≫ locDToA1 c) := by
    rw [hj01_eq]; exact IsOpenImmersion.of_isLocalization (denomPoly c * X)
  have _ : IsOpenImmersion j01 := IsOpenImmersion.of_comp j01 (locDToA1 c)
  have hr01 : Set.range (j01 ≫ locDToA1 c).base = ((VD ⊓ basicOpenX : A1.Opens) : Set A1) := by
    rw [hj01_eq]
    exact (PrimeSpectrum.localization_away_comap_range (LocDX c) (denomPoly c * X)).trans
      (congrArg SetLike.coe (PrimeSpectrum.basicOpen_mul (denomPoly c) X))
  have h01 : j01 ≫ locDToA1 c ≫ g = k01 ≫ locToA1 ≫ g := by
    rw [← Category.assoc, hjk, Category.assoc]
  obtain ⟨_, _, hu⟩ := glueTwo VD basicOpenX hcov (locDToA1 c) locToA1
    (PrimeSpectrum.localization_away_comap_range (LocD c) (denomPoly c)) range_locToA1
    j01 k01 hjk hr01 (locDToA1 c ≫ g) (locToA1 ≫ g) h01
  exact (hu f ⟨hD, hX⟩).trans (hu g ⟨rfl, rfl⟩).symm

private lemma gc_comp_p1 (c : ℂ) : gcHom c ≫ p1 = p1 := by
  refine p1_hom_ext ?_ ?_
  · rw [← Category.assoc, away0_gc, Category.assoc, away0_comp_p1]
    exact specMap_comp_toSpecC (shiftAlg c).toRingHom Polynomial.C
      (RingHom.ext (shiftAlg c).commutes)
  · rw [← Category.assoc, away1_gc, away1_comp_p1]
    refine a1_hom_ext_of_loc c ?_ ?_
    · rw [← Category.assoc, locD_f1Shift, Category.assoc, away1_comp_p1]
      exact (specMap_comp_toSpecC (g1D c) ((algebraMap ℂ[X] (LocD c)).comp Polynomial.C)
        (RingHom.ext fun z => eval₂_C _ _)).trans
        (specMap_comp_toSpecC (algebraMap ℂ[X] (LocD c))
          ((algebraMap ℂ[X] (LocD c)).comp Polynomial.C) rfl).symm
    · rw [← Category.assoc, locX_f1Shift, Category.assoc, away0_comp_p1]
      exact (specMap_comp_toSpecC (g1X c) ((algebraMap ℂ[X] LocX).comp Polynomial.C)
        (RingHom.ext fun z => eval₂_C _ _)).trans
        (specMap_comp_toSpecC (algebraMap ℂ[X] LocX)
          ((algebraMap ℂ[X] LocX).comp Polynomial.C) rfl).symm

private noncomputable def gc (c : ℂ) : CMorphism p1 p1 := ⟨gcHom c, gc_comp_p1 c⟩

private lemma gc_zero : gc 0 = ⟨𝟙 P1, Category.id_comp p1⟩ := by
  apply Subtype.ext
  change gcHom 0 = 𝟙 P1
  refine p1_hom_ext ?_ ?_
  · rw [away0_gc, Category.comp_id]
    have hs0 : shiftSpec 0 = 𝟙 A1 := by
      dsimp only [shiftSpec]
      exact (congrArg Spec.map (CommRingCat.hom_ext
        (Polynomial.ringHom_ext (fun z => by simp [shiftAlg]) (by simp [shiftAlg])))).trans
        (Spec.map_id _)
    rw [hs0, Category.id_comp]
  · rw [away1_gc, Category.comp_id]
    refine a1_hom_ext_of_loc 0 ?_ ?_
    · rw [locD_f1Shift]
      congr 1
      dsimp only [locDToA1]
      congr 2
      refine Polynomial.ringHom_ext (fun z => by simp [g1D]) ?_
      have hd0 : denomPoly 0 = 1 := by simp [denomPoly]
      have hinv1 : IsLocalization.Away.invSelf (S := LocD 0) (denomPoly 0) = 1 := by
        have hm := IsLocalization.Away.mul_invSelf (S := LocD 0) (denomPoly 0)
        simpa [hd0, map_one, one_mul] using hm
      simp [g1D, hinv1]
    · rw [locX_f1Shift]
      have hinv2 : Spec.map (CommRingCat.ofHom (g1X 0)) = invLocSpec ≫ locToA1 := by
        dsimp only [invLocSpec, locToA1]
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2
        exact Polynomial.ringHom_ext
          (fun z => (eval₂_C _ _).trans (invLocHom_C z).symm)
          (by simp [g1X, eval₂_X, invLocHom_X])
      rw [hinv2, Category.assoc, locToA1_away0_eq_away1]
      simp only [← Category.assoc, invLocSpec_comp_self, Category.id_comp]

/-! ### Section 5: Complex points of `ℙ¹_ℂ`, joint analytic continuity, and the tube lemma -/

private lemma hom_appLE_top {S T : Scheme.{0}} (k : S ⟶ T) :
    k.appLE ⊤ ⊤ le_rfl = k.appTop := by
  dsimp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
  refine (congrArg (k.app ⊤ ≫ ·) ?_).trans (Category.comp_id _)
  exact (congrArg S.presheaf.map
    (Subsingleton.elim _ (𝟙 (Opposite.op (⊤ : S.Opens))))).trans
    (CategoryTheory.Functor.map_id S.presheaf (Opposite.op (⊤ : S.Opens)))

private noncomputable def specCPt : specC := (⊥ : PrimeSpectrum ℂ)

private lemma specC_eq (u : specC) : u = specCPt := by
  have _ : u.asIdeal.IsPrime := u.isPrime
  exact PrimeSpectrum.ext (Ideal.eq_bot_of_prime u.asIdeal)

private noncomputable def a1Pt (z : ℂ) : specC ⟶ A1 :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z))

private lemma a1Pt_comp_toSpecC (z : ℂ) : a1Pt z ≫ a1ToSpecC = 𝟙 specC :=
  (specMap_comp_toSpecC (Polynomial.evalRingHom z) (RingHom.id ℂ)
    (RingHom.ext fun _ => eval_C)).trans (Spec.map_id (CommRingCat.of ℂ))

private lemma a1Pt_base (z : ℂ) : (a1Pt z).base specCPt = maxPtC z := by
  apply PrimeSpectrum.ext
  ext p
  change p ∈ Ideal.comap (Polynomial.evalRingHom z) ⊥ ↔ p ∈ (maxPtC z).asIdeal
  rw [Ideal.mem_comap, Ideal.mem_bot, mem_maxPtC_iff]
  rfl

private noncomputable def chartPt (j : A1 ⟶ P1) (hjp : j ≫ p1 = a1ToSpecC) (z : ℂ) :
    CPoints p1 :=
  ⟨a1Pt z ≫ j, by rw [Category.assoc, hjp, a1Pt_comp_toSpecC]⟩

private noncomputable def pt0 (z : ℂ) : CPoints p1 := chartPt away0 away0_comp_p1 z

private noncomputable def pt1 (w : ℂ) : CPoints p1 := chartPt away1 away1_comp_p1 w

private lemma a1_cpoint_eq (f : specC ⟶ A1) (hf : f ≫ a1ToSpecC = 𝟙 specC) :
    f = a1Pt ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
      (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv.hom X))) := by
  let ψ : ℂ[X] →+* ℂ :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv ≫ f.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
  have hf_eq : f = Spec.map (CommRingCat.ofHom ψ) := by
    obtain ⟨ϕ, rfl⟩ := Spec.map_surjective f
    congr 1
    have hnat := Scheme.ΓSpecIso_inv_naturality ϕ
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv ≫ (Spec.map ϕ).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = ϕ := by
      rw [← Category.assoc, ← hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact h1.symm
  have hcomm : ψ.comp Polynomial.C = RingHom.id ℂ := by
    have h1 : Spec.map (CommRingCat.ofHom (ψ.comp Polynomial.C)) =
        Spec.map (𝟙 (CommRingCat.of ℂ)) :=
      (specMap_comp_toSpecC ψ (ψ.comp Polynomial.C) rfl).symm.trans
        ((congrArg (· ≫ a1ToSpecC) hf_eq.symm).trans (hf.trans (Spec.map_id _).symm))
    exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp h1)
  set z0 : ℂ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
    (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv.hom X))
  rw [hf_eq]
  exact congrArg Spec.map (CommRingCat.hom_ext (Polynomial.ringHom_ext
    (fun z => (RingHom.congr_fun hcomm z).trans eval_C.symm)
    (show ψ X = X.eval z0 by rw [eval_X]; rfl)))

private noncomputable def secX (U : P1.Opens) (j : A1 ⟶ P1) [IsOpenImmersion j]
    (hj : Set.range j.base = (U : Set P1)) : Γ(P1, U) :=
  let e : (U : Scheme.{0}) ≅ A1 := IsOpenImmersion.isoOfRangeEq U.ι j (by simp [hj])
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv ≫ e.hom.appTop ≫ U.topIso.hom).hom X

private lemma chart_cpoint_eq (U : P1.Opens) (j : A1 ⟶ P1) [IsOpenImmersion j]
    (hj : Set.range j.base = (U : Set P1)) (hjp : j ≫ p1 = a1ToSpecC)
    (x : CPoints p1) (hx : ⊤ ≤ x.1 ⁻¹ᵁ U) :
    x.1 = a1Pt (evalSection U (secX U j hj) x hx) ≫ j := by
  let e : (U : Scheme.{0}) ≅ A1 := IsOpenImmersion.isoOfRangeEq U.ι j (by simp [hj])
  have hrange : Set.range x.1.base ⊆ Set.range j.base := by
    rw [hj]; rintro _ ⟨u, rfl⟩; exact hx (show u ∈ (⊤ : specC.Opens) from trivial)
  let f : specC ⟶ A1 := IsOpenImmersion.lift j x.1 hrange
  have hfj : f ≫ j = x.1 := IsOpenImmersion.lift_fac j x.1 hrange
  have hfp : f ≫ a1ToSpecC = 𝟙 specC := by rw [← hjp, ← Category.assoc, hfj, x.2]
  have hfeq := a1_cpoint_eq f hfp
  suffices hval : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
      (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv.hom X)) =
      evalSection U (secX U j hj) x hx by
    rw [← hfj, ← hval, ← hfeq]
  dsimp only [evalSection, secX]
  congr 1
  have hmor : e.hom.appTop ≫ U.topIso.hom ≫ x.1.appLE U ⊤ hx = f.appTop := by
    have hfl : (f ≫ e.inv) ≫ U.ι = x.1 := by
      rw [Category.assoc, IsOpenImmersion.isoOfRangeEq_inv_fac, hfj]
    have happ : U.topIso.hom ≫ x.1.appLE U ⊤ hx = (f ≫ e.inv).appTop := by
      have hc : ∀ {k1 k2 : specC ⟶ P1} (h : k1 = k2) (hl : ⊤ ≤ k1 ⁻¹ᵁ U),
          k1.appLE U ⊤ hl = k2.appLE U ⊤ (h ▸ hl) := by rintro _ _ rfl _; rfl
      rw [← hc hfl (by rw [hfl]; exact hx),
        ← Scheme.Hom.appLE_comp_appLE (f ≫ e.inv) U.ι U ⊤ ⊤ (fun y _ => y.2) le_rfl]
      have h1 : U.ι.appLE U ⊤ (fun y _ => y.2) = U.topIso.inv := by
        dsimp only [Scheme.Opens.topIso_inv, Scheme.Hom.appLE]
        congr 2
      rw [← Category.assoc, h1, U.topIso.hom_inv_id, Category.id_comp, hom_appLE_top]
    rw [happ, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.Hom.comp_appTop,
      e.inv_hom_id, Scheme.Hom.id_appTop, Category.id_comp]
  exact ConcreteCategory.congr_hom
    (congrArg ((Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv ≫ ·) hmor.symm) X

private def omega0 : Set (CPoints p1) := {x | ⊤ ≤ x.1 ⁻¹ᵁ U0}

private def omega1 : Set (CPoints p1) := {x | ⊤ ≤ x.1 ⁻¹ᵁ U1}

private lemma isOpen_omega0 : IsOpen omega0 :=
  TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨U0, 1, Set.univ, isOpen_univ, Set.ext fun _ =>
      ⟨fun h => ⟨h, Set.mem_univ _⟩, fun ⟨h, _⟩ => h⟩⟩

private lemma isOpen_omega1 : IsOpen omega1 :=
  TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨U1, 1, Set.univ, isOpen_univ, Set.ext fun _ =>
      ⟨fun h => ⟨h, Set.mem_univ _⟩, fun ⟨h, _⟩ => h⟩⟩

private noncomputable def coord0 (x : omega0) : ℂ :=
  evalSection U0 (secX U0 away0 range_away0) x.1 x.2

private noncomputable def coord1 (x : omega1) : ℂ :=
  evalSection U1 (secX U1 away1 range_away1) x.1 x.2

private lemma pt0_coord0 (x : omega0) : pt0 (coord0 x) = x.1 :=
  Subtype.ext (chart_cpoint_eq U0 away0 range_away0 away0_comp_p1 x.1 x.2).symm

private lemma pt1_coord1 (x : omega1) : pt1 (coord1 x) = x.1 :=
  Subtype.ext (chart_cpoint_eq U1 away1 range_away1 away1_comp_p1 x.1 x.2).symm

private lemma continuous_coord0 : Continuous coord0 := by
  rw [continuous_def]
  intro O hO
  have hS : IsOpen {x : CPoints p1 |
      ∃ hx : ⊤ ≤ x.1 ⁻¹ᵁ U0, evalSection U0 (secX U0 away0 range_away0) x hx ∈ O} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨U0, secX U0 away0 range_away0, O, hO, rfl⟩
  have heq : coord0 ⁻¹' O = (Subtype.val : omega0 → CPoints p1) ⁻¹'
      {x : CPoints p1 |
        ∃ hx : ⊤ ≤ x.1 ⁻¹ᵁ U0, evalSection U0 (secX U0 away0 range_away0) x hx ∈ O} := by
    ext ⟨x, hx⟩
    exact ⟨fun h => ⟨hx, h⟩, fun ⟨_, h⟩ => h⟩
  rw [heq]; exact isOpen_induced hS

private lemma continuous_coord1 : Continuous coord1 := by
  rw [continuous_def]
  intro O hO
  have hS : IsOpen {x : CPoints p1 |
      ∃ hx : ⊤ ≤ x.1 ⁻¹ᵁ U1, evalSection U1 (secX U1 away1 range_away1) x hx ∈ O} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨U1, secX U1 away1 range_away1, O, hO, rfl⟩
  have heq : coord1 ⁻¹' O = (Subtype.val : omega1 → CPoints p1) ⁻¹'
      {x : CPoints p1 |
        ∃ hx : ⊤ ≤ x.1 ⁻¹ᵁ U1, evalSection U1 (secX U1 away1 range_away1) x hx ∈ O} := by
    ext ⟨x, hx⟩
    exact ⟨fun h => ⟨hx, h⟩, fun ⟨_, h⟩ => h⟩
  rw [heq]; exact isOpen_induced hS

private lemma continuous_chartPt (j : A1 ⟶ P1) (hjp : j ≫ p1 = a1ToSpecC) :
    Continuous (chartPt j hjp) := by
  let pt : ℂ → CPoints p1 := chartPt j hjp
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨V, s, O, hO, rfl⟩
  rw [isOpen_iff_forall_mem_open]
  rintro z0 ⟨hz0, hs0⟩
  have hmem : maxPtC z0 ∈ j ⁻¹ᵁ V := by
    rw [← a1Pt_base z0]
    exact hz0 (show specCPt ∈ (⊤ : specC.Opens) from trivial)
  obtain ⟨Wb, ⟨Ub, ⟨Q, hUQ⟩, hWU⟩, hz0Q, hQV⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hmem (j ⁻¹ᵁ V).2
  subst hWU; subst hUQ
  have hQz0 : Q.eval z0 ≠ 0 := fun h0 => hz0Q ((mem_maxPtC_iff z0 Q).mpr h0)
  let locQ : Spec (CommRingCat.of (Localization.Away Q)) ⟶ A1 :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] (Localization.Away Q)))
  have hlocQ_le : ⊤ ≤ (locQ ≫ j) ⁻¹ᵁ V := by
    intro u _
    apply hQV
    have hr : PrimeSpectrum.comap (algebraMap ℂ[X] (Localization.Away Q)) u ∈
        Set.range (PrimeSpectrum.comap (algebraMap ℂ[X] (Localization.Away Q))) := ⟨u, rfl⟩
    rwa [PrimeSpectrum.localization_away_comap_range (Localization.Away Q) Q] at hr
  let sLoc : Localization.Away Q :=
    (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away Q))).hom.hom
      (((locQ ≫ j).appLE V ⊤ hlocQ_le).hom s)
  obtain ⟨⟨P, sPow⟩, hPs⟩ := IsLocalization.surj (Submonoid.powers Q) sLoc
  obtain ⟨k, hsk⟩ := sPow.2
  have hPs' : sLoc * algebraMap ℂ[X] (Localization.Away Q) (Q ^ k) =
      algebraMap ℂ[X] (Localization.Away Q) P := by simpa only [← hsk] using hPs
  have heval_eq : ∀ (z : ℂ) (hz : Q.eval z ≠ 0),
      ∃ hpt : ⊤ ≤ (pt z).1 ⁻¹ᵁ V,
        evalSection V s (pt z) hpt = P.eval z / (Q.eval z) ^ k := by
    intro z hz
    have hpt : ⊤ ≤ (pt z).1 ⁻¹ᵁ V := by
      intro u _
      rw [specC_eq u]
      change j.base ((a1Pt z).base specCPt) ∈ V
      rw [a1Pt_base z]
      exact hQV fun h => hz ((mem_maxPtC_iff z Q).mp h)
    refine ⟨hpt, ?_⟩
    let evQ : Localization.Away Q →+* ℂ :=
      IsLocalization.Away.lift Q (show IsUnit ((Polynomial.evalRingHom z) Q) from hz.isUnit)
    have hfac : Spec.map (CommRingCat.ofHom evQ) ≫ locQ = a1Pt z := by
      dsimp only [locQ, a1Pt]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext
        (RingHom.ext fun p => away_lift_eq Q (Polynomial.evalRingHom z) hz.isUnit p))
    have hev_s : evQ sLoc = evalSection V s (pt z) hpt := by
      dsimp only [sLoc, evalSection]
      have h1 : (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away Q))).hom ≫
          CommRingCat.ofHom evQ =
          (Spec.map (CommRingCat.ofHom evQ)).appTop ≫
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom :=
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom evQ)).symm
      have h2 := ConcreteCategory.congr_hom h1 (((locQ ≫ j).appLE V ⊤ hlocQ_le).hom s)
      refine h2.trans ?_
      change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
          ((((locQ ≫ j).appLE V ⊤ hlocQ_le) ≫ (Spec.map (CommRingCat.ofHom evQ)).appTop).hom s) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom (((pt z).1.appLE V ⊤ hpt).hom s)
      congr 1
      have hpt_eq : Spec.map (CommRingCat.ofHom evQ) ≫ (locQ ≫ j) = (pt z).1 := by
        rw [← Category.assoc, hfac]; rfl
      have hc : ∀ {k1 k2 : specC ⟶ P1} (h : k1 = k2) (hl : ⊤ ≤ k1 ⁻¹ᵁ V),
          k1.appLE V ⊤ hl = k2.appLE V ⊤ (h ▸ hl) := by rintro _ _ rfl _; rfl
      have hcomp : (locQ ≫ j).appLE V ⊤ hlocQ_le ≫
          (Spec.map (CommRingCat.ofHom evQ)).appTop =
          (Spec.map (CommRingCat.ofHom evQ) ≫ (locQ ≫ j)).appLE V ⊤
            (by rw [hpt_eq]; exact hpt) :=
        (congrArg ((locQ ≫ j).appLE V ⊤ hlocQ_le ≫ ·)
          (hom_appLE_top (Spec.map (CommRingCat.ofHom evQ))).symm).trans
          (Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom evQ)) (locQ ≫ j) V ⊤ ⊤
            hlocQ_le (fun _ _ => trivial))
      exact ConcreteCategory.congr_hom (hcomp.trans (hc hpt_eq _)) s
    have hmul : evalSection V s (pt z) hpt * (Q.eval z) ^ k = P.eval z := by
      have h := congrArg evQ hPs'
      rw [map_mul, hev_s, away_lift_eq Q (Polynomial.evalRingHom z) hz.isUnit (Q ^ k),
        away_lift_eq Q (Polynomial.evalRingHom z) hz.isUnit P, map_pow] at h
      exact h
    exact (eq_div_iff (pow_ne_zero k hz)).mpr hmul
  let Uopen : Set ℂ := {z : ℂ | Q.eval z ≠ 0} ∩ (fun z : ℂ => P.eval z / (Q.eval z) ^ k) ⁻¹' O
  have hQopen : IsOpen {z : ℂ | Q.eval z ≠ 0} := isOpen_ne.preimage Q.continuous
  have hrat_cont : ContinuousOn (fun z : ℂ => P.eval z / (Q.eval z) ^ k) {z : ℂ | Q.eval z ≠ 0} :=
    P.continuous.continuousOn.div (Q.continuous.pow k).continuousOn fun z hz => pow_ne_zero k hz
  have hUopen : IsOpen Uopen := hrat_cont.isOpen_inter_preimage hQopen hO
  refine ⟨Uopen, fun z ⟨hzQ, hzO⟩ => ?_, hUopen, hQz0, ?_⟩
  · obtain ⟨hpt, heq⟩ := heval_eq z hzQ
    exact ⟨hpt, heq.symm ▸ hzO⟩
  · obtain ⟨_, heq⟩ := heval_eq z0 hQz0
    change P.eval z0 / (Q.eval z0) ^ k ∈ O
    rwa [← heq]

private lemma continuous_pt0 : Continuous pt0 := continuous_chartPt away0 away0_comp_p1

private lemma continuous_pt1 : Continuous pt1 := continuous_chartPt away1 away1_comp_p1

private lemma gc_on_pt0 (c z : ℂ) : cPointsMap (gc c) (pt0 z) = pt0 (z - c) := by
  apply Subtype.ext
  change (a1Pt z ≫ away0) ≫ gcHom c = a1Pt (z - c) ≫ away0
  rw [Category.assoc, away0_gc, ← Category.assoc]
  refine congrArg (· ≫ away0) ((Spec.map_comp (CommRingCat.ofHom (shiftAlg c).toRingHom)
    (CommRingCat.ofHom (Polynomial.evalRingHom z))).symm.trans
    (congrArg Spec.map (CommRingCat.hom_ext
      (Polynomial.ringHom_ext (fun w => by simp [shiftAlg]) (by simp [shiftAlg])))))

private lemma gc_on_pt1 (c w : ℂ) (hw : 1 - c * w ≠ 0) :
    cPointsMap (gc c) (pt1 w) = pt1 (w / (1 - c * w)) := by
  apply Subtype.ext
  change (a1Pt w ≫ away1) ≫ gcHom c = a1Pt (w / (1 - c * w)) ≫ away1
  rw [Category.assoc, away1_gc]
  have hdw : (denomPoly c).eval w = 1 - c * w := by simp [denomPoly]
  have hwu : IsUnit ((Polynomial.evalRingHom w) (denomPoly c)) := by
    change IsUnit ((denomPoly c).eval w); rw [hdw]; exact hw.isUnit
  let evD : LocD c →+* ℂ :=
    IsLocalization.Away.lift (g := Polynomial.evalRingHom w) (denomPoly c) hwu
  have hevD : ∀ p : ℂ[X], evD (algebraMap ℂ[X] (LocD c) p) = p.eval w :=
    fun p => away_lift_eq (denomPoly c) (Polynomial.evalRingHom w) hwu p
  have hfac : (Spec.map (CommRingCat.ofHom evD) : specC ⟶ Spec (CommRingCat.of (LocD c))) ≫
      locDToA1 c = a1Pt w :=
    (Spec.map_comp (CommRingCat.ofHom (algebraMap ℂ[X] (LocD c)))
      (CommRingCat.ofHom evD)).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hevD)))
  rw [show a1Pt w ≫ f1Shift c =
      (Spec.map (CommRingCat.ofHom evD) ≫ locDToA1 c) ≫ f1Shift c from
        congrArg (· ≫ f1Shift c) hfac.symm,
    Category.assoc, locD_f1Shift, ← Category.assoc]
  refine congrArg (· ≫ away1) ((Spec.map_comp (CommRingCat.ofHom (g1D c))
    (CommRingCat.ofHom evD)).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_)))
  refine Polynomial.ringHom_ext
    (fun z => show evD (g1D c (C z)) = (C z).eval _ by
      rw [show g1D c (C z) = algebraMap ℂ[X] (LocD c) (C z) from eval₂_C _ _, hevD, eval_C, eval_C])
    (show evD (g1D c X) = (X : ℂ[X]).eval (w / (1 - c * w)) by
      rw [eval_X, show g1D c X = _ from eval₂_X _ _, map_mul, hevD X, eval_X, eq_div_iff hw,
        mul_assoc]
      have hinv : evD (IsLocalization.Away.invSelf (denomPoly c)) * (1 - c * w) = 1 := by
        rw [← hdw, ← hevD (denomPoly c), ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf,
          map_one]
      rw [hinv, mul_one])

private lemma pt1_not_omega0_imp_zero (w : ℂ) (h : pt1 w ∉ omega0) : w = 0 := by
  by_contra hw
  apply h
  intro u _
  rw [specC_eq u]
  change away1.base ((a1Pt w).base specCPt) ∈ U0
  rw [a1Pt_base w]
  exact (away1_mem_U0_iff (maxPtC w)).mpr
    (fun hmem => hw (by simpa using (mem_maxPtC_iff w X).mp hmem))

private lemma continuous_gc_eval :
    Continuous (fun p : ℂ × CPoints p1 => cPointsMap (gc p.1) p.2) := by
  let Φ : ℂ × CPoints p1 → CPoints p1 := fun p => cPointsMap (gc p.1) p.2
  rw [continuous_iff_continuousAt]
  rintro ⟨c0, x0p⟩
  by_cases hx0 : x0p ∈ omega0
  · let G0 : Set (ℂ × CPoints p1) := Set.univ ×ˢ omega0
    have hG0 : IsOpen G0 := isOpen_univ.prod isOpen_omega0
    have hmem : (c0, x0p) ∈ G0 := ⟨trivial, hx0⟩
    let ψ0 : G0 → CPoints p1 := fun q => pt0 (coord0 ⟨q.1.2, q.2.2⟩ - q.1.1)
    have hψ0 : Continuous ψ0 :=
      continuous_pt0.comp ((continuous_coord0.comp
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun q => q.2.2)).sub
        (continuous_fst.comp continuous_subtype_val))
    have hcon : ContinuousOn Φ G0 := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert hψ0 using 1
      ext ⟨⟨c, x⟩, _, hx⟩
      change cPointsMap (gc c) x = pt0 (coord0 ⟨x, hx⟩ - c)
      rw [← gc_on_pt0 c (coord0 ⟨x, hx⟩), pt0_coord0 ⟨x, hx⟩]
    exact hcon.continuousAt (hG0.mem_nhds hmem)
  · have hx1 : x0p ∈ omega1 := by
      intro u _
      have hu : x0p.1.base u ∈ (U0 ⊔ U1 : P1.Opens) := by rw [U0_sup_U1]; trivial
      rcases hu with hu0 | hu1
      · exfalso; apply hx0; intro v _; rwa [specC_eq v, ← specC_eq u]
      · exact hu1
    have hc1_zero : coord1 ⟨x0p, hx1⟩ = 0 :=
      pt1_not_omega0_imp_zero _ (by rw [pt1_coord1 ⟨x0p, hx1⟩]; exact hx0)
    let H1 : Set (ℂ × omega1) := {q | 1 - q.1 * coord1 q.2 ≠ 0}
    have hH1 : IsOpen H1 :=
      isOpen_ne.preimage (continuous_const.sub
        (continuous_fst.mul (continuous_coord1.comp continuous_snd)))
    let G1 : Set (ℂ × CPoints p1) := {p | ∃ h1 : p.2 ∈ omega1, 1 - p.1 * coord1 ⟨p.2, h1⟩ ≠ 0}
    have hG1 : IsOpen G1 := by
      let S1 : Set (ℂ × CPoints p1) := Set.univ ×ˢ omega1
      have hsub : IsOpen S1 := isOpen_univ.prod isOpen_omega1
      let emb : S1 → ℂ × omega1 := fun q => (q.1.1, ⟨q.1.2, q.2.2⟩)
      have hemb : Continuous emb :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun q => q.2.2)
      have hpre : IsOpen ((Subtype.val : S1 → ℂ × CPoints p1) '' (emb ⁻¹' H1)) :=
        hsub.isOpenMap_subtype_val _ (hH1.preimage hemb)
      convert hpre using 1
      ext ⟨c, x⟩
      constructor
      · rintro ⟨hx, hne⟩; exact ⟨⟨(c, x), trivial, hx⟩, hne, rfl⟩
      · rintro ⟨⟨⟨_, _⟩, _, hx⟩, hne, hcx⟩; cases hcx; exact ⟨hx, hne⟩
    have hmem : (c0, x0p) ∈ G1 := ⟨hx1, by simp [hc1_zero]⟩
    have hcon : ContinuousOn Φ G1 := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hw : Continuous (fun q : G1 => coord1 ⟨q.1.2, q.2.1⟩) :=
        continuous_coord1.comp
          (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun q => q.2.1)
      have hc : Continuous (fun q : G1 => q.1.1) := continuous_fst.comp continuous_subtype_val
      have hrat : Continuous (fun q : G1 =>
          coord1 ⟨q.1.2, q.2.1⟩ / (1 - q.1.1 * coord1 ⟨q.1.2, q.2.1⟩)) :=
        hw.div (continuous_const.sub (hc.mul hw)) fun q => q.2.2
      convert continuous_pt1.comp hrat using 1
      ext ⟨⟨c, x⟩, hx, hne⟩
      change cPointsMap (gc c) x = pt1 (coord1 ⟨x, hx⟩ / (1 - c * coord1 ⟨x, hx⟩))
      rw [← gc_on_pt1 c (coord1 ⟨x, hx⟩) hne, pt1_coord1 ⟨x, hx⟩]
    exact hcon.continuousAt (hG1.mem_nhds hmem)

private lemma exists_ball_gc_mem {W : Set (CMorphism p1 p1)}
    (hW : IsOpen W) (h0 : (⟨𝟙 P1, Category.id_comp p1⟩ : CMorphism p1 p1) ∈ W) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : ℂ, ‖c‖ < r → gc c ∈ W := by
  let sub : Set (Set (CMorphism p1 p1)) :=
    {S | ∃ (K : Set (CPoints p1)) (V : Set (CPoints p1)),
      IsCompact K ∧ IsOpen V ∧ S = {g | Set.MapsTo (cPointsMap g) K V}}
  have hsub_ball : ∀ S ∈ sub, gc 0 ∈ S → ∃ r : ℝ, 0 < r ∧ ∀ c : ℂ, ‖c‖ < r → gc c ∈ S := by
    rintro _ ⟨K, V, hK, hV, rfl⟩ hS0
    let Φ : ℂ × CPoints p1 → CPoints p1 := fun p => cPointsMap (gc p.1) p.2
    have hΦV : IsOpen (Φ ⁻¹' V) := hV.preimage continuous_gc_eval
    have hpt : ∀ x : CPoints p1, ∃ (r : ℝ) (N : Set (CPoints p1)),
        0 < r ∧ IsOpen N ∧ x ∈ N ∧ (x ∈ K → Metric.ball (0 : ℂ) r ×ˢ N ⊆ Φ ⁻¹' V) := by
      intro x
      by_cases hx : x ∈ K
      · obtain ⟨M, N, hM, hN, h0M, hxN, hMN⟩ := isOpen_prod_iff.mp hΦV 0 x (hS0 hx)
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hM 0 h0M
        exact ⟨r, N, hr, hN, hxN, fun _ => (Set.prod_mono hball Set.Subset.rfl).trans hMN⟩
      · exact ⟨1, Set.univ, zero_lt_one, isOpen_univ, trivial, fun h => absurd h hx⟩
    choose rFn nFn hrFn hnOpen hxn hprod using hpt
    obtain ⟨t, htK, htcov⟩ := hK.elim_nhds_subcover nFn
      (fun x _ => (hnOpen x).mem_nhds (hxn x))
    have hpos : ∀ s : Finset (CPoints p1), ∃ r : ℝ, 0 < r ∧ ∀ y ∈ s, r ≤ rFn y := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨1, zero_lt_one, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
      | insert a s _ ih =>
        obtain ⟨r0, hr0, hle0⟩ := ih
        refine ⟨min (rFn a) r0, lt_min (hrFn a) hr0, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hle0 y hys)
    obtain ⟨r, hr, hrle⟩ := hpos t
    refine ⟨r, hr, fun c hc x hx => ?_⟩
    have hxU := htcov hx
    simp only [Set.mem_iUnion] at hxU
    obtain ⟨y, hyt, hxy⟩ := hxU
    have hcb : c ∈ Metric.ball (0 : ℂ) (rFn y) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hc (hrle y hyt)
    have hmemV : (c, x) ∈ Φ ⁻¹' V :=
      hprod y (htK y hyt) (Set.mk_mem_prod hcb hxy)
    exact hmemV
  rw [← gc_zero] at h0
  have hgen : ∀ T : Set (CMorphism p1 p1), IsOpen T →
      ∀ g ∈ T, ∃ F : Set (Set (CMorphism p1 p1)), F ⊆ sub ∧ F.Finite ∧ g ∈ ⋂₀ F ∧ ⋂₀ F ⊆ T := by
    intro T hT
    induction hT with
    | basic S hS =>
      exact fun g hg => ⟨{S}, Set.singleton_subset_iff.mpr hS, Set.finite_singleton S,
        by simpa using hg, by simp⟩
    | univ =>
      exact fun g _ => ⟨∅, Set.empty_subset _, Set.finite_empty, by simp, by simp⟩
    | inter S1 S2 _ _ ih1 ih2 =>
      intro g ⟨hg1, hg2⟩
      obtain ⟨F1, h1s, h1f, hgF1, hF1⟩ := ih1 g hg1
      obtain ⟨F2, h2s, h2f, hgF2, hF2⟩ := ih2 g hg2
      refine ⟨F1 ∪ F2, Set.union_subset h1s h2s, h1f.union h2f, ?_, ?_⟩
      · rw [Set.sInter_union]; exact ⟨hgF1, hgF2⟩
      · rw [Set.sInter_union]; exact Set.inter_subset_inter hF1 hF2
    | sUnion Us _ ih =>
      intro g ⟨S, hSU, hgS⟩
      obtain ⟨F, hFs, hFf, hgF, hFS⟩ := ih S hSU g hgS
      exact ⟨F, hFs, hFf, hgF, hFS.trans (Set.subset_sUnion_of_mem hSU)⟩
  obtain ⟨F, hFsub, hFfin, h0F, hFW⟩ := hgen W hW (gc 0) h0
  suffices hF : ∃ r : ℝ, 0 < r ∧ ∀ c : ℂ, ‖c‖ < r → gc c ∈ ⋂₀ F by
    obtain ⟨r, hr, hrc⟩ := hF
    exact ⟨r, hr, fun c hc => hFW (hrc c hc)⟩
  classical
  obtain ⟨t, rfl⟩ := hFfin.exists_finset_coe
  clear hFfin hFW
  revert hFsub h0F
  induction t using Finset.induction_on with
  | empty =>
    intro _ _
    exact ⟨1, zero_lt_one, fun _ _ => by simp⟩
  | insert S t _ ih =>
    intro hsub h0m
    simp only [Finset.coe_insert, Set.sInter_insert, Set.mem_inter_iff] at h0m ⊢
    have hS : S ∈ sub := hsub (by simp)
    have ht : (↑t : Set (Set (CMorphism p1 p1))) ⊆ sub :=
      fun T hT => hsub (by simp [hT])
    obtain ⟨r1, hr1, hc1⟩ := hsub_ball S hS h0m.1
    obtain ⟨r2, hr2, hc2⟩ := ih ht h0m.2
    exact ⟨min r1 r2, lt_min hr1 hr2, fun c hc =>
      ⟨hc1 c (lt_of_lt_of_le hc (min_le_left _ _)),
       hc2 c (lt_of_lt_of_le hc (min_le_right _ _))⟩⟩

/-! ### Section 6: Final assembly of the disproof -/

private lemma chart_affine_etale {U : Scheme.{0}} (h : U ⟶ P1) [Etale h]
    (V : U.Opens) (hVaff : IsAffineOpen V)
    (Uc : P1.Opens) (j : A1 ⟶ P1) [IsOpenImmersion j]
    (hj : Set.range j.base = (Uc : Set P1))
    (hVU : (V : Set U) ⊆ (h ⁻¹ᵁ Uc : U.Opens)) :
    ∃ φ : ℂ[X] →+* Γ(U, V),
      RingHom.Etale φ ∧
      hVaff.fromSpec ≫ h = Spec.map (CommRingCat.ofHom φ) ≫ j := by
  let ec : (Uc : Scheme.{0}) ≅ A1 :=
    IsOpenImmersion.isoOfRangeEq Uc.ι j (by simp [hj])
  have hrangeU : Set.range (V.ι ≫ h).base ⊆ Set.range Uc.ι.base := by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨v, rfl⟩; exact hVU v.2
  have hrange : Set.range (V.ι ≫ h).base ⊆ Set.range j.base := by
    rw [hj]; rintro _ ⟨v, rfl⟩; exact hVU v.2
  let fU : (V : Scheme.{0}) ⟶ (Uc : Scheme.{0}) :=
    IsOpenImmersion.lift Uc.ι (V.ι ≫ h) hrangeU
  let f : (V : Scheme.{0}) ⟶ A1 := IsOpenImmersion.lift j (V.ι ≫ h) hrange
  have hf_fac : f ≫ j = V.ι ≫ h := IsOpenImmersion.lift_fac j (V.ι ≫ h) hrange
  have hfe : f = fU ≫ ec.hom := by
    rw [← cancel_mono j, hf_fac, Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac,
      IsOpenImmersion.lift_fac]
  have _ : Etale (V.ι ≫ h) := inferInstance
  have _ : Etale fU :=
    MorphismProperty.of_postcomp @Etale fU Uc.ι (inferInstance : Etale Uc.ι)
      (by rw [IsOpenImmersion.lift_fac]; infer_instance)
  have _ : Etale f := by rw [hfe]; infer_instance
  have _ : IsAffine (V : Scheme.{0}) := hVaff
  let φ : ℂ[X] →+* Γ(U, V) :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv ≫ f.appTop ≫ V.topIso.hom).hom
  have happ : RingHom.Etale f.appTop.hom := by
    have h1 := HasRingHomProperty.appLE @Etale f inferInstance
      ⟨⊤, isAffineOpen_top A1⟩ ⟨⊤, isAffineOpen_top (V : Scheme.{0})⟩ le_rfl
    rwa [hom_appLE_top f] at h1
  have hinv_et : RingHom.Etale (Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv.hom :=
    RingHom.Etale.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv)
  have htop_et : RingHom.Etale V.topIso.hom.hom :=
    RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso V.topIso.hom)
  have hφ_et : RingHom.Etale φ := by
    let _ : Algebra ℂ[X] Γ(A1, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv.hom.toAlgebra
    let _ : Algebra Γ(A1, ⊤) Γ(V, ⊤) := f.appTop.hom.toAlgebra
    let _ : Algebra Γ(V, ⊤) Γ(U, V) := V.topIso.hom.hom.toAlgebra
    let _ : Algebra ℂ[X] Γ(V, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv ≫ f.appTop).hom.toAlgebra
    let _ : Algebra ℂ[X] Γ(U, V) := φ.toAlgebra
    have _ : IsScalarTower ℂ[X] Γ(A1, ⊤) Γ(V, ⊤) := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower ℂ[X] Γ(V, ⊤) Γ(U, V) := IsScalarTower.of_algebraMap_eq' rfl
    have _ : Algebra.Etale ℂ[X] Γ(A1, ⊤) := hinv_et.toAlgebra
    have _ : Algebra.Etale Γ(A1, ⊤) Γ(V, ⊤) := happ.toAlgebra
    have _ : Algebra.Etale Γ(V, ⊤) Γ(U, V) := htop_et.toAlgebra
    have _ : Algebra.Etale ℂ[X] Γ(V, ⊤) := Algebra.Etale.comp ℂ[X] Γ(A1, ⊤) Γ(V, ⊤)
    exact Algebra.Etale.comp ℂ[X] Γ(V, ⊤) Γ(U, V)
  refine ⟨φ, hφ_et, ?_⟩
  have hfm : hVaff.isoSpec.inv ≫ f = Spec.map (CommRingCat.ofHom φ) := by
    dsimp only [φ]
    simp only [CommRingCat.ofHom_hom, Spec.map_comp]
    rw [← cancel_epi hVaff.isoSpec.hom, Iso.hom_inv_id_assoc]
    have hto : hVaff.isoSpec.hom ≫ Spec.map V.topIso.hom = (V : Scheme.{0}).toSpecΓ := by
      rw [← cancel_mono (Spec.map V.topIso.inv), Category.assoc, ← Spec.map_comp,
        Iso.inv_hom_id, Spec.map_id, Category.comp_id]
      exact hVaff.isoSpec_hom
    rw [← Category.assoc, ← Category.assoc, hto, Category.assoc,
      ← Scheme.toSpecΓ_naturality_assoc f]
    have ha1 : A1.toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv = 𝟙 A1 := by
      let g := (Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv
      obtain ⟨ψ, hψ⟩ := Spec.map_surjective (A1.toSpecΓ ≫ Spec.map g)
      rw [← hψ, ← Spec.map_id]
      refine congrArg Spec.map ?_
      rw [← cancel_mono g, Category.id_comp, Scheme.ΓSpecIso_inv_naturality, hψ,
        Scheme.Hom.comp_appTop, ← Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality g, Category.assoc, Scheme.toSpecΓ_appTop,
        Iso.inv_hom_id, Category.comp_id]
    rw [ha1, Category.comp_id]
  rw [← IsAffineOpen.isoSpec_inv_ι, Category.assoc, ← hf_fac, ← Category.assoc, hfm]

private lemma preimage_U0_nonempty {U : Scheme.{0}} [Nonempty U] (h : U ⟶ P1) [Etale h] :
    ((h ⁻¹ᵁ U0 : U.Opens) : Set U).Nonempty := by
  obtain ⟨u0⟩ := (inferInstance : Nonempty U)
  have hu01 : h.base u0 ∈ (U0 ⊔ U1 : P1.Opens) := by rw [U0_sup_U1]; trivial
  rcases hu01 with hu0 | hu1
  · exact ⟨u0, hu0⟩
  · obtain ⟨V, hVaff, huV, hVU1⟩ :=
      exists_isAffineOpen_mem_and_subset (show u0 ∈ h ⁻¹ᵁ U1 from hu1)
    obtain ⟨φ, hφ_et, hcomm⟩ := chart_affine_etale h V hVaff U1 away1 range_away1 hVU1
    let _ : Algebra ℂ[X] Γ(U, V) := φ.toAlgebra
    have _ : Algebra.Etale ℂ[X] Γ(U, V) := hφ_et.toAlgebra
    have hopen : IsOpen (Set.range (PrimeSpectrum.comap φ)) :=
      (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
        (R := ℂ[X]) (S := Γ(U, V))).isOpen_range
    have _ : Nonempty (PrimeSpectrum Γ(U, V)) :=
      Nonempty.map hVaff.isoSpec.hom.base (⟨⟨u0, huV⟩⟩ : Nonempty (V : Scheme.{0}))
    have hne : (Set.range (PrimeSpectrum.comap φ)).Nonempty := Set.range_nonempty _
    have hXne : (basicOpenX : Set A1).Nonempty :=
      ⟨maxPtC 1, fun h =>
        one_ne_zero ((eval_X (x := (1 : ℂ))).symm.trans ((mem_maxPtC_iff 1 X).mp h))⟩
    obtain ⟨_, _, ⟨qA, hqA⟩, hqX⟩ :=
      (IrreducibleSpace.isIrreducible_univ (X := A1)).2 _ _ hopen basicOpenX.2
        ⟨hne.some, trivial, hne.some_mem⟩ ⟨hXne.some, trivial, hXne.some_mem⟩
    refine ⟨hVaff.fromSpec.base qA, ?_⟩
    change (hVaff.fromSpec ≫ h).base qA ∈ U0
    rw [hcomm]
    change away1.base (PrimeSpectrum.comap φ qA) ∈ U0
    exact (away1_mem_U0_iff (PrimeSpectrum.comap φ qA)).mpr (hqA.symm ▸ hqX)

private lemma disproof_impl : ¬ (type_of% @OMA.S_mo_429231.main) := by
  intro hmain
  obtain ⟨W, hWopen, h0W, U, _, h, hUqp, _, hLift⟩ :=
    hmain P1 P1 P1 p1 p1 p1 p1_isProjectiveVariety p1_isProjectiveVariety p1_isProjectiveVariety
      (Multiplicative (ZMod 2)) p1Action pi1 pi1_isCategoricalQuotient
      ⟨𝟙 P1, Category.id_comp p1⟩
  obtain ⟨r, hr, hrc⟩ := exists_ball_gc_mem hWopen h0W
  have _ : ConnectedSpace U := hUqp.2.1
  obtain ⟨u0, hu0⟩ := preimage_U0_nonempty h.1
  obtain ⟨V, hVaff, huV, hVU0⟩ :=
    exists_isAffineOpen_mem_and_subset (show u0 ∈ h.1 ⁻¹ᵁ U0 from hu0)
  obtain ⟨φ, hφ_et, hfrom_h⟩ := chart_affine_etale h.1 V hVaff U0 away0 range_away0 hVU0
  have hnt : Nontrivial Γ(U, V) := by
    have _ : Nonempty (PrimeSpectrum Γ(U, V)) :=
      Nonempty.map hVaff.isoSpec.hom.base (⟨⟨u0, huV⟩⟩ : Nonempty (V : Scheme.{0}))
    exact (PrimeSpectrum.nonempty_iff_nontrivial (R := Γ(U, V))).mp inferInstance
  obtain ⟨c, τ, hcr, hτC, hτX⟩ := exists_etale_dual_lift φ hφ_et hnt hr
  obtain ⟨F, hF⟩ := hLift (gc c) (hrc c hcr)
  let η : Spec (CommRingCat.of DualC) ⟶ U :=
    Spec.map (CommRingCat.ofHom τ) ≫ hVaff.fromSpec
  let δ : ℂ[X] →+* DualC := τ.comp (φ.comp (shiftAlg c).toRingHom)
  have hδX : δ X = dualEps := by
    change τ (φ (shiftAlg c X)) = dualEps
    rw [show shiftAlg c X = X - C c from aeval_X (X - C c), map_sub, map_sub, hτX,
      show τ (φ (C c)) = algebraMap ℂ DualC c from RingHom.congr_fun hτC c, add_sub_cancel_left]
  have hηFπ : η ≫ F.1 ≫ pi1Hom = Spec.map (CommRingCat.ofHom δ) ≫ away0 := by
    change η ≫ F.1 ≫ pi1.1 = _
    rw [hF]
    change (Spec.map (CommRingCat.ofHom τ) ≫ hVaff.fromSpec) ≫ h.1 ≫ gcHom c = _
    rw [Category.assoc, ← Category.assoc hVaff.fromSpec, hfrom_h, Category.assoc, away0_gc]
    have hsc : Spec.map (CommRingCat.ofHom τ) ≫
        (Spec.map (CommRingCat.ofHom φ) ≫ shiftSpec c) =
        Spec.map (CommRingCat.ofHom δ) :=
      (congrArg (Spec.map (CommRingCat.ofHom τ) ≫ ·)
        (Spec.map_comp (CommRingCat.ofHom (shiftAlg c).toRingHom)
          (CommRingCat.ofHom φ)).symm).trans
        (Spec.map_comp (CommRingCat.ofHom (φ.comp (shiftAlg c).toRingHom))
          (CommRingCat.ofHom τ)).symm
    rw [← Category.assoc (Spec.map (CommRingCat.ofHom φ)),
      ← Category.assoc (Spec.map (CommRingCat.ofHom τ)), hsc]
  have hηF_range : Set.range (η ≫ F.1).base ⊆ Set.range away0.base := by
    rw [range_away0]
    rintro _ ⟨q, rfl⟩
    have hq : (η ≫ F.1).base q ∈ pi1Hom ⁻¹ᵁ U0 := by
      change (η ≫ F.1 ≫ pi1Hom).base q ∈ U0
      rw [hηFπ]
      change (Spec.map (CommRingCat.ofHom δ) ≫ away0).base q ∈ (U0 : Set P1)
      rw [← range_away0]
      exact ⟨(Spec.map (CommRingCat.ofHom δ)).base q, rfl⟩
    rwa [pi1_preimage_U0] at hq
  let ℓ : Spec (CommRingCat.of DualC) ⟶ A1 := IsOpenImmersion.lift away0 (η ≫ F.1) hηF_range
  have hℓ : ℓ ≫ away0 = η ≫ F.1 := IsOpenImmersion.lift_fac away0 (η ≫ F.1) hηF_range
  have hℓsq : ℓ ≫ sqSpec = Spec.map (CommRingCat.ofHom δ) := by
    rw [← cancel_mono away0, Category.assoc, ← away0_pi1, ← Category.assoc, hℓ, Category.assoc,
      hηFπ]
  obtain ⟨ωCat, hω⟩ := Spec.map_surjective ℓ
  rw [← hω, show sqSpec = Spec.map (CommRingCat.ofHom sqAlg.toRingHom) from rfl,
    ← Spec.map_comp] at hℓsq
  have hring := congrArg (fun k => k.hom X) (Spec.map_inj.mp hℓsq)
  change ωCat.hom (sqAlg X) = δ X at hring
  rw [show sqAlg X = X * X by rw [show sqAlg X = X ^ 2 from aeval_X (X ^ 2), sq], map_mul,
    hδX] at hring
  exact no_sq_eq_dualEps (ωCat.hom X) hring

end Mo429231Proof

/-- Disproof of the uniform étale lifting question (MathOverflow 429231). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429231.main) :=
  Mo429231Proof.disproof_impl
