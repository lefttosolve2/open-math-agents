import OMAStatements.S_mo_483756

-- Problem: Inert primes described by congruences
-- Upstream: statements/mo-483756.lean (declaration OMA.S_mo_483756.main)
-- Credit: @oddscope11


open Polynomial IntermediateField NumberField

namespace OMA.K483756

/-- the real fourth root of two -/
noncomputable def ar : ℝ := Real.sqrt (Real.sqrt 2)

theorem ar_pow : ar ^ 4 = 2 := by
  have h1 : ar ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg 2)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc ar ^ 4 = (ar ^ 2) ^ 2 := by ring
    _ = 2 := by rw [h1, h2]

theorem ar_ne : ar ≠ 0 := by
  intro h
  have := ar_pow
  rw [h] at this
  norm_num at this

noncomputable def a : ℂ := (ar : ℂ)

theorem a_pow : a ^ 4 = 2 := by
  unfold a
  rw [← Complex.ofReal_pow, ar_pow]
  norm_num

theorem a_int : IsIntegral ℤ a := by
  refine ⟨X ^ 4 - C 2, monic_X_pow_sub_C _ (by norm_num), ?_⟩
  simp [a_pow]

theorem a_intQ : IsIntegral ℚ a := a_int.tower_top

theorem poly_irr : Irreducible (X ^ 4 - C 2 : ℚ[X]) := by
  have hm : (X ^ 4 - C 2 : ℤ[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
  have hirr : Irreducible (X ^ 4 - C 2 : ℤ[X]) := by
    have hdeg : (X ^ 4 - C 2 : ℤ[X]).natDegree = 4 := natDegree_X_pow_sub_C
    have hE : (X ^ 4 - C 2 : ℤ[X]).IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; norm_num
      · intro n hn
        rw [hdeg] at hn
        rw [Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, coeff_C]
        rw [if_neg (by omega)]
        split_ifs <;> norm_num
      · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, coeff_C]
        norm_num
    refine hE.irreducible ?_ hm.isPrimitive (by rw [hdeg]; norm_num)
    rw [Ideal.span_singleton_prime (by norm_num)]
    exact Int.prime_two
  have h := (Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hm).1 hirr
  have e : (X ^ 4 - C 2 : ℤ[X]).map (algebraMap ℤ ℚ) = (X ^ 4 - C 2 : ℚ[X]) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    norm_num
  rwa [e] at h

theorem minpoly_a : minpoly ℚ a = X ^ 4 - C 2 := by
  refine (minpoly.eq_of_irreducible_of_monic poly_irr ?_ (monic_X_pow_sub_C _ (by norm_num))).symm
  simp [a_pow]

noncomputable abbrev K : IntermediateField ℚ ℂ := ℚ⟮a⟯

noncomputable instance : FiniteDimensional ℚ K := adjoin.finiteDimensional a_intQ

noncomputable instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

theorem rankK : Module.finrank ℚ K = 4 := by
  rw [adjoin.finrank a_intQ, minpoly_a, natDegree_X_pow_sub_C]

theorem exists_hom (y : ℂ) (hy : y ^ 4 = 2) :
    ∃ φ : K →ₐ[ℚ] ℂ, φ (AdjoinSimple.gen ℚ a) = y := by
  have hpb : (adjoin.powerBasis a_intQ).gen = AdjoinSimple.gen ℚ a := adjoin.powerBasis_gen a_intQ
  have hy' : aeval y (minpoly ℚ (adjoin.powerBasis a_intQ).gen) = 0 := by
    have hmp : minpoly ℚ (adjoin.powerBasis a_intQ).gen = X ^ 4 - C 2 := by
      rw [adjoin.powerBasis_gen]
      exact (minpoly_gen ℚ a).trans minpoly_a
    rw [hmp]
    simp [hy]
  refine ⟨(adjoin.powerBasis a_intQ).lift y hy', ?_⟩
  rw [← hpb]
  exact PowerBasis.lift_gen _ _ _

noncomputable def al : 𝓞 K := ⟨AdjoinSimple.gen ℚ a, by
  rw [mem_integralClosure_iff]
  refine (isIntegral_algebraMap_iff (A := K) (B := ℂ) (algebraMap K ℂ).injective).1 ?_
  rw [AdjoinSimple.algebraMap_gen]
  exact a_int⟩

theorem al_coe : (algebraMap (𝓞 K) K al) = AdjoinSimple.gen ℚ a := rfl

theorem al_pow : al ^ 4 = 2 := by
  apply RingOfIntegers.coe_injective
  apply (algebraMap K ℂ).injective
  rw [map_pow, map_pow, al_coe, AdjoinSimple.algebraMap_gen, a_pow, map_ofNat, map_ofNat]

/-- a rational algebraic integer is an integer -/
theorem rat_int (q : ℚ) (h : IsIntegral ℤ (q : ℂ)) : ∃ z : ℤ, (z : ℚ) = q := by
  have h' : IsIntegral ℤ q := by
    refine (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ) (algebraMap ℚ ℂ).injective).1 ?_
    simpa using h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
  exact ⟨z, by simpa using hz⟩

theorem trace_key (p : ℕ) (hp : p ≠ 0) (u v : ℤ)
    (h : (p : 𝓞 K) ∣ al ^ 2 + (u : 𝓞 K) * al + (v : 𝓞 K)) : (p : ℤ) ∣ 4 * v := by
  obtain ⟨β, hβ⟩ := h
  have hint : ∀ φ : K →ₐ[ℚ] ℂ, IsIntegral ℤ (φ (algebraMap (𝓞 K) K β)) := by
    intro φ
    exact (RingOfIntegers.isIntegral_coe β).map (φ.restrictScalars ℤ)
  have hval : ∀ φ : K →ₐ[ℚ] ℂ, (p : ℂ) * φ (algebraMap (𝓞 K) K β) =
      φ (AdjoinSimple.gen ℚ a) ^ 2 + u * φ (AdjoinSimple.gen ℚ a) + v := by
    intro φ
    have h1 := congrArg (fun x => φ (algebraMap (𝓞 K) K x)) hβ
    simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, al_coe] at h1
    exact h1.symm
  have hI : Complex.I ^ 4 = 1 := Complex.I_pow_four
  obtain ⟨φ0, h0⟩ := exists_hom a a_pow
  obtain ⟨φ1, h1⟩ := exists_hom (Complex.I * a) (by rw [mul_pow, hI, a_pow, one_mul])
  obtain ⟨φ2, h2⟩ := exists_hom (-a) (by rw [neg_pow, a_pow]; norm_num)
  obtain ⟨φ3, h3⟩ := exists_hom (-(Complex.I * a)) (by rw [neg_pow, mul_pow, hI, a_pow]; norm_num)
  have e0 := hval φ0
  have e1 := hval φ1
  have e2 := hval φ2
  have e3 := hval φ3
  rw [h0] at e0
  rw [h1] at e1
  rw [h2] at e2
  rw [h3] at e3
  have hsum := ((hint φ0).add (hint φ1)).add ((hint φ2).add (hint φ3))
  set S := φ0 (algebraMap (𝓞 K) K β) + φ1 (algebraMap (𝓞 K) K β) +
    (φ2 (algebraMap (𝓞 K) K β) + φ3 (algebraMap (𝓞 K) K β)) with hS
  have hpS : (p : ℂ) * S = 4 * v := by
    have : (p : ℂ) * S = (p * φ0 (algebraMap (𝓞 K) K β) + p * φ1 (algebraMap (𝓞 K) K β)) +
      (p * φ2 (algebraMap (𝓞 K) K β) + p * φ3 (algebraMap (𝓞 K) K β)) := by rw [hS]; ring
    rw [this, e0, e1, e2, e3]
    have hI2 := Complex.I_sq
    linear_combination (2 * a ^ 2) * hI2
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hSq : S = (((4 * v : ℚ) / p : ℚ) : ℂ) := by
    push_cast
    rw [eq_div_iff hpC, mul_comm, hpS]
  rw [hSq] at hsum
  obtain ⟨z, hz⟩ := rat_int _ hsum
  refine ⟨z, ?_⟩
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  rw [eq_div_iff hpQ] at hz
  have : (z : ℚ) * p = 4 * v := hz
  have h' : z * (p : ℤ) = 4 * v := by exact_mod_cast this
  rw [← h']; ring

theorem not_inert_two : ¬ (Ideal.span {((2 : ℕ) : 𝓞 K)} : Ideal (𝓞 K)).IsPrime := by
  intro hP
  have h1 : al ^ 4 ∈ (Ideal.span {((2 : ℕ) : 𝓞 K)} : Ideal (𝓞 K)) := by
    rw [al_pow]
    exact Ideal.subset_span (by simp)
  have h2 := hP.mem_of_pow_mem _ h1
  rw [Ideal.mem_span_singleton] at h2
  obtain ⟨β, hβ⟩ := h2
  have h3 : (2 : 𝓞 K) * (8 * β ^ 4) = 2 * 1 := by
    have := al_pow
    rw [hβ] at this
    push_cast at this
    linear_combination this
  have h4 : (8 : 𝓞 K) * β ^ 4 = 1 := mul_left_cancel₀ (by norm_num) h3
  obtain ⟨φ, -⟩ := exists_hom a a_pow
  have hint : IsIntegral ℤ (φ (algebraMap (𝓞 K) K (β ^ 4))) :=
    (RingOfIntegers.isIntegral_coe (β ^ 4)).map (φ.restrictScalars ℤ)
  have h5 := congrArg (fun x => φ (algebraMap (𝓞 K) K x)) h4
  simp only [map_mul, map_one, map_ofNat] at h5
  have h6 : φ (algebraMap (𝓞 K) K (β ^ 4)) = ((1 / 8 : ℚ) : ℂ) := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    linear_combination h5 / 8
  rw [h6] at hint
  obtain ⟨z, hz⟩ := rat_int _ hint
  have : (8 * z : ℚ) = 1 := by rw [hz]; norm_num
  have h8 : 8 * z = 1 := by exact_mod_cast this
  omega

theorem dvd_four_mul {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {v : ℤ} (h : (p : ℤ) ∣ 4 * v) : (p : ℤ) ∣ v := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  rcases hp'.dvd_or_dvd h with h | h
  · exfalso
    have h4 : (p : ℤ) ∣ 2 ^ 2 := by norm_num; exact h
    have := hp'.dvd_of_dvd_pow h4
    have h5 : p ∣ 2 := by exact_mod_cast this
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h5)
  · exact h

theorem not_dvd_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : ¬ (p : ℤ) ∣ 2 := by
  intro h
  have h5 : p ∣ 2 := by exact_mod_cast h
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h5)

/-- If `x^4 - 2` factors as a product of two quadratics of the special shape mod `p`, `p` is not inert. -/
theorem not_inert_of_factor {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (u v u' v' : ℤ)
    (hf : (p : 𝓞 K) ∣ (al ^ 2 + (u : 𝓞 K) * al + (v : 𝓞 K)) * (al ^ 2 + (u' : 𝓞 K) * al + (v' : 𝓞 K)))
    (hv : ¬ (p : ℤ) ∣ v) (hv' : ¬ (p : ℤ) ∣ v') :
    ¬ (Ideal.span {(p : 𝓞 K)} : Ideal (𝓞 K)).IsPrime := by
  intro hP
  rw [← Ideal.mem_span_singleton] at hf
  rcases hP.mem_or_mem hf with h | h
  · rw [Ideal.mem_span_singleton] at h
    exact hv (dvd_four_mul hp h2 (trace_key p hp.ne_zero u v h))
  · rw [Ideal.mem_span_singleton] at h
    exact hv' (dvd_four_mul hp h2 (trace_key p hp.ne_zero u' v' h))

theorem mod_of_inert {p : ℕ} (hp : p.Prime)
    (hP : (Ideal.span {(p : 𝓞 K)} : Ideal (𝓞 K)).IsPrime) : p % 8 = 5 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by
    rintro rfl
    exact not_inert_two hP
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  by_contra hne
  have hcases : (p % 8 = 1 ∨ p % 8 = 7) ∨ p % 8 = 3 := by omega
  rcases hcases with h | h
  · obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_two_iff h2).2 h
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective s
    have hd : (p : ℤ) ∣ t * t - 2 := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      push_cast
      exact hs
    have ht : ¬ (p : ℤ) ∣ t := by
      intro h'
      have : (p : ℤ) ∣ 2 := by
        have := dvd_sub (h'.mul_right t) hd
        simpa using this
      exact not_dvd_two hp h2 this
    refine not_inert_of_factor hp h2 0 (-t) 0 t ?_ (by rwa [dvd_neg]) ht hP
    obtain ⟨w, hw⟩ := hd
    refine ⟨-(w : 𝓞 K), ?_⟩
    have hw' : (t : 𝓞 K) * t - 2 = p * w := by exact_mod_cast congrArg (fun z : ℤ => (z : 𝓞 K)) hw
    have h4 := al_pow
    push_cast
    linear_combination h4 - hw'
  · -- p = 3 mod 8
    obtain ⟨b0, hb0⟩ := (ZMod.exists_sq_eq_neg_two_iff h2).2 (Or.inr h)
    have h2' : (2 : ZMod p) ≠ 0 := by
      intro h0
      have : ((2 : ℤ) : ZMod p) = 0 := by exact_mod_cast h0
      exact not_dvd_two hp h2 ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).1 this)
    have hb0n : b0 ≠ 0 := by
      rintro rfl
      apply h2'
      have : (-2 : ZMod p) = 0 := by rw [hb0]; ring
      simpa using this
    have hodd2 : Odd (p / 2) := by
      rw [Nat.odd_iff]; omega
    have hex : ∃ b c : ZMod p, b * b = -2 ∧ c * c = 2 * b := by
      have hx : 2 * b0 ≠ 0 := mul_ne_zero h2' hb0n
      rcases ZMod.pow_div_two_eq_neg_one_or_one p hx with h1 | h1
      · obtain ⟨c, hc⟩ := (ZMod.euler_criterion p hx).2 h1
        exact ⟨b0, c, hb0.symm, hc.symm⟩
      · have hx' : 2 * (-b0) ≠ 0 := mul_ne_zero h2' (neg_ne_zero.2 hb0n)
        have h3 : (2 * (-b0)) ^ (p / 2) = 1 := by
          have : 2 * (-b0) = (-1) * (2 * b0) := by ring
          rw [this, mul_pow, h1, hodd2.neg_one_pow]; ring
        obtain ⟨c, hc⟩ := (ZMod.euler_criterion p hx').2 h3
        exact ⟨-b0, c, by rw [hb0]; ring, hc.symm⟩
    obtain ⟨b, c, hb, hc⟩ := hex
    obtain ⟨B, rfl⟩ := ZMod.intCast_surjective b
    obtain ⟨c', rfl⟩ := ZMod.intCast_surjective c
    have hd1 : (p : ℤ) ∣ B * B - (-2) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      push_cast
      exact hb.symm
    have hd2 : (p : ℤ) ∣ c' * c' - 2 * B := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      push_cast
      exact hc.symm
    have hB : ¬ (p : ℤ) ∣ B := by
      intro h'
      have : (p : ℤ) ∣ 2 := by
        have := dvd_sub hd1 (h'.mul_right B)
        simpa using this
      exact not_dvd_two hp h2 this
    refine not_inert_of_factor hp h2 c' B (-c') B ?_ hB hB hP
    obtain ⟨w, hw⟩ := hd1
    obtain ⟨w2, hw2⟩ := hd2
    refine ⟨(w : 𝓞 K) - w2 * al ^ 2, ?_⟩
    have hw' : (B : 𝓞 K) * B - (-2) = p * w := by exact_mod_cast congrArg (fun z : ℤ => (z : 𝓞 K)) hw
    have hw2' : (c' : 𝓞 K) * c' - 2 * B = p * w2 := by exact_mod_cast congrArg (fun z : ℤ => (z : 𝓞 K)) hw2
    have h4 := al_pow
    push_cast
    linear_combination h4 + hw' - al ^ 2 * hw2'

theorem inert_of_mod {p : ℕ} (hp : p.Prime) (h5 : p % 8 = 5) :
    (Ideal.span {(p : 𝓞 K)} : Ideal (𝓞 K)).IsPrime := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by rintro rfl; norm_num at h5
  have hnormI : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 4 := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, rankK]
  have hItop : (Ideal.span {(p : 𝓞 K)} : Ideal (𝓞 K)) ≠ ⊤ := by
    intro h
    rw [← Ideal.absNorm_eq_one_iff, hnormI] at h
    have := hp.one_lt
    have h' := Nat.one_lt_pow (n := 4) (by norm_num) this
    omega
  obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal _ hItop
  have hdvd : Ideal.absNorm P ∣ p ^ 4 := by
    rw [← hnormI]; exact Ideal.absNorm_dvd_absNorm_of_le hIP
  obtain ⟨f, hf4, hf⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hf
    exact hPmax.ne_top hf
  have hf4' : f = 4 := by
    by_contra hfne
    letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    have hcard : Nat.card (𝓞 K ⧸ P) = p ^ f := by
      rw [← hf, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    haveI : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
    letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
    have hcard' : Fintype.card (𝓞 K ⧸ P) = p ^ f := by rw [← Nat.card_eq_fintype_card, hcard]
    set q : 𝓞 K →+* 𝓞 K ⧸ P := Ideal.Quotient.mk P with hq
    have hpz : (p : 𝓞 K ⧸ P) = 0 := by
      have : q (p : 𝓞 K) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hIP (Ideal.subset_span rfl))
      simpa using this
    have h20 : (2 : 𝓞 K ⧸ P) ≠ 0 := by
      intro h0
      have h1 : ((2 * (p / 2) + 1 : ℕ) : 𝓞 K ⧸ P) = 0 := by
        rw [show 2 * (p / 2) + 1 = p by omega, hpz]
      push_cast at h1
      rw [h0, zero_mul, zero_add] at h1
      exact one_ne_zero h1
    have hx4 : q al ^ 4 = 2 := by
      rw [← map_pow, al_pow, map_ofNat]
    have hx0 : q al ≠ 0 := by
      intro h0
      rw [h0] at hx4
      apply h20
      rw [← hx4]; ring
    have hN : q al ^ (p ^ f - 1) = 1 := by
      rw [← hcard']; exact FiniteField.pow_card_sub_one_eq_one _ hx0
    -- 2 ^ (p/2) = -1
    have hns : (2 : ZMod p) ^ (p / 2) = -1 := by
      have h2' : (2 : ZMod p) ≠ 0 := by
        intro h0
        have : ((2 : ℤ) : ZMod p) = 0 := by exact_mod_cast h0
        exact not_dvd_two hp h2 ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).1 this)
      rcases ZMod.pow_div_two_eq_neg_one_or_one p h2' with h1 | h1
      · exfalso
        have := (ZMod.exists_sq_eq_two_iff h2).1 ((ZMod.euler_criterion p h2').2 h1)
        omega
      · exact h1
    have hm1 : (2 : 𝓞 K ⧸ P) ^ (p / 2) = -1 := by
      have hd : (p : ℤ) ∣ 2 ^ (p / 2) - (-1) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        push_cast
        exact hns.symm
      obtain ⟨w, hw⟩ := hd
      have := congrArg (fun z : ℤ => (z : 𝓞 K ⧸ P)) hw
      push_cast at this
      rw [hpz, zero_mul] at this
      linear_combination this
    obtain ⟨m, hm⟩ : ∃ m, p / 2 = 2 * (2 * m + 1) := ⟨p / 8, by omega⟩
    have h8 : q al ^ (8 * (2 * m + 1)) = -1 := by
      rw [show 8 * (2 * m + 1) = 4 * (p / 2) by omega, pow_mul, hx4, hm1]
    obtain ⟨t, ht⟩ : ∃ t, p ^ f - 1 ∣ 8 * (2 * t + 1) := by
      have hfc : f = 1 ∨ f = 2 ∨ f = 3 := by omega
      obtain ⟨j, hj⟩ : ∃ j, p = 8 * j + 5 := ⟨p / 8, by omega⟩
      rcases hfc with rfl | rfl | rfl
      · refine ⟨j, ⟨2, ?_⟩⟩
        rw [hj]; simp only [pow_one]; omega
      · refine ⟨4 * j ^ 2 + 5 * j + 1, ⟨1, ?_⟩⟩
        have : p ^ 2 = 8 * (2 * (4 * j ^ 2 + 5 * j + 1) + 1) + 1 := by rw [hj]; ring
        omega
      · refine ⟨64 * j ^ 3 + 120 * j ^ 2 + 75 * j + 15, ⟨2, ?_⟩⟩
        have : p ^ 3 = 4 * (2 * (64 * j ^ 3 + 120 * j ^ 2 + 75 * j + 15) + 1) + 1 := by rw [hj]; ring
        omega
    have h9 : q al ^ (8 * (2 * t + 1)) = 1 := by
      obtain ⟨w, hw⟩ := ht
      rw [hw, pow_mul, hN, one_pow]
    have hA : (q al ^ (8 * (2 * m + 1))) ^ (2 * t + 1) = -1 := by
      rw [h8, Odd.neg_one_pow ⟨t, rfl⟩]
    have hB : (q al ^ (8 * (2 * m + 1))) ^ (2 * t + 1) = 1 := by
      rw [← pow_mul, show 8 * (2 * m + 1) * (2 * t + 1) = 8 * (2 * t + 1) * (2 * m + 1) by ring,
        pow_mul, h9, one_pow]
    apply h20
    have : (1 : 𝓞 K ⧸ P) = -1 := hB.symm.trans hA
    linear_combination this
  have hEq : Ideal.span {(p : 𝓞 K)} = P := by
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 hIP
    have h1 : p ^ 4 = p ^ 4 * Ideal.absNorm J := by
      calc p ^ 4 = Ideal.absNorm (P * J) := by rw [← hJ, hnormI]
        _ = p ^ 4 * Ideal.absNorm J := by rw [map_mul, hf, hf4']
    have h2 : Ideal.absNorm J = 1 := by
      have hpos : 0 < p ^ 4 := pow_pos hp.pos 4
      exact (Nat.eq_of_mul_eq_mul_left hpos (by rw [mul_one]; exact h1)).symm
    rw [Ideal.absNorm_eq_one_iff] at h2
    rw [hJ, h2, Ideal.mul_top]
  rw [hEq]
  exact hPmax.isPrime

theorem K_real : K ≤ (Complex.ofRealAm.restrictScalars ℚ).fieldRange := by
  rw [adjoin_simple_le_iff]
  exact ⟨ar, rfl⟩

theorem not_galois : ¬ IsGalois ℚ K := by
  intro hG
  obtain ⟨φ, hφ⟩ := exists_hom (Complex.I * a) (by rw [mul_pow, Complex.I_pow_four, a_pow, one_mul])
  have hmem : Complex.I * a ∈ K := by
    have h1 : φ.fieldRange = K := @AlgHom.fieldRange_of_normal ℚ ℂ _ _ _ K (by convert hG.to_normal; exact Subsingleton.elim _ _) φ
    rw [← h1, ← hφ]
    exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := K_real hmem
  have hr' : (r : ℂ) = Complex.I * a := hr
  have him := congrArg Complex.im hr'
  unfold a at him
  simp at him
  exact ar_ne him.symm

theorem final : type_of% @OMA.S_mo_483756.main := by
  intro H
  have hG := H K ⟨5, by norm_num, inert_of_mod (by norm_num) (by norm_num)⟩ ⟨8, by norm_num, {5}, ?_⟩
  · exact not_galois hG.1
  · intro p hp
    have hmod : (p : ZMod 8) ∈ ({5} : Set (ZMod 8)) ↔ p % 8 = 5 := by
      rw [Set.mem_singleton_iff, show (5 : ZMod 8) = ((5 : ℕ) : ZMod 8) by norm_num,
        ZMod.natCast_eq_natCast_iff']
    rw [hmod]
    exact ⟨mod_of_inert hp, inert_of_mod hp⟩

end OMA.K483756

theorem OMA.solution : type_of% @OMA.S_mo_483756.main := OMA.K483756.final
