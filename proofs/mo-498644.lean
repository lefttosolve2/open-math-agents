import OMAStatements.S_mo_498644

open Polynomial

namespace OMA.Aux

theorem multiset_prod_form {K L : Type} [Field K] [Field L] [Algebra K L] (α : L)
    (s : Multiset L) (hs : ∀ r ∈ s, ∃ c : K, c ≠ 0 ∧ r = α * algebraMap K L c) :
    ∃ c : K, c ≠ 0 ∧ s.prod = α ^ Multiset.card s * algebraMap K L c := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | cons r s ih =>
    obtain ⟨c, hc, hcs⟩ := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
    obtain ⟨c', hc', hr⟩ := hs r (Multiset.mem_cons_self r s)
    refine ⟨c' * c, mul_ne_zero hc' hc, ?_⟩
    rw [Multiset.prod_cons, hcs, hr, Multiset.card_cons, map_mul]
    ring

theorem poly_irred {K : Type} [Field K] (n : ℕ) (hn : 1 ≤ n) (ζ : K)
    (hζ : IsPrimitiveRoot ζ n) (b : K) (hb : ∀ c : K, ∀ d : ℕ, 2 ≤ d → c ^ d ≠ b) :
    Irreducible (X ^ n - C b : K[X]) := by
  have hmon : (X ^ n - C b : K[X]).Monic := monic_X_pow_sub_C b (by omega)
  have hdeg : (X ^ n - C b : K[X]).natDegree = n := natDegree_X_pow_sub_C
  rw [hmon.irreducible_iff_natDegree]
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg natDegree h
    rw [hdeg, natDegree_one] at this
    omega
  intro g h hg hh hgh
  by_contra hcon
  push Not at hcon
  obtain ⟨hg0, hh0⟩ := hcon
  have hdsum : g.natDegree + h.natDegree = n := by
    rw [← hdeg, ← hgh, hg.natDegree_mul hh]
  set d := g.natDegree with hd
  have hb0 : b ≠ 0 := by
    intro hb0
    exact hb 0 2 le_rfl (by simp [hb0])
  let L := SplittingField (X ^ n - C b : K[X])
  have hfs : ((X ^ n - C b : K[X]).map (algebraMap K L)).Splits := SplittingField.splits _
  have hf0 : (X ^ n - C b : K[X]).map (algebraMap K L) ≠ 0 := (hmon.map _).ne_zero
  have hgdvd : g.map (algebraMap K L) ∣ (X ^ n - C b : K[X]).map (algebraMap K L) :=
    Polynomial.map_dvd _ ⟨h, hgh.symm⟩
  have hgs : (g.map (algebraMap K L)).Splits := hfs.of_dvd hf0 hgdvd
  have hgm : (g.map (algebraMap K L)).Monic := hg.map _
  have hcard : (g.map (algebraMap K L)).roots.card = d := by
    rw [← hgs.natDegree_eq_card_roots, hg.natDegree_map]
  -- every root r of g satisfies r ^ n = b
  have hroot : ∀ r ∈ (g.map (algebraMap K L)).roots, r ^ n = algebraMap K L b := by
    intro r hr
    have hr' : r ∈ ((X ^ n - C b : K[X]).map (algebraMap K L)).roots :=
      Multiset.mem_of_le ((roots.le_of_dvd hf0 hgdvd)) hr
    rw [mem_roots hf0, IsRoot, eval_map] at hr'
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at hr'
    exact sub_eq_zero.mp hr'
  obtain ⟨α, hα⟩ : ∃ α, α ∈ (g.map (algebraMap K L)).roots := by
    apply Multiset.card_pos_iff_exists_mem.mp
    omega
  have hαn := hroot α hα
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hαn
    exact hb0 ((algebraMap K L).injective (by rw [← hαn, map_zero]))
  have hζL : IsPrimitiveRoot (algebraMap K L ζ) n := hζ.map_of_injective (algebraMap K L).injective
  have : NeZero n := ⟨by omega⟩
  have hform : ∀ r ∈ (g.map (algebraMap K L)).roots,
      ∃ c : K, c ≠ 0 ∧ r = α * algebraMap K L c := by
    intro r hr
    have hrn := hroot r hr
    have : (r / α) ^ n = 1 := by
      rw [div_pow, hrn, hαn, div_self]
      rw [← hαn]; exact pow_ne_zero _ hα0
    obtain ⟨i, -, hi⟩ := hζL.eq_pow_of_pow_eq_one this
    refine ⟨ζ ^ i, pow_ne_zero _ (hζ.ne_zero (by omega)), ?_⟩
    rw [map_pow, hi]
    exact (mul_div_cancel₀ r hα0).symm
  obtain ⟨c, hc0, hcprod⟩ := multiset_prod_form α _ hform
  have hco := hgs.coeff_zero_eq_prod_roots_of_monic hgm
  rw [hcprod, hcard, coeff_map, hg.natDegree_map] at hco
  -- α ^ d ∈ K
  obtain ⟨c1, hc1⟩ : ∃ c1 : K, α ^ d = algebraMap K L c1 := by
    refine ⟨g.coeff 0 / ((-1) ^ d * c), ?_⟩
    rw [map_div₀, hco, map_mul, map_pow, map_neg, map_one]
    have : algebraMap K L c ≠ 0 := by simpa using hc0
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ (by norm_num)) this)]
    ring
  -- gcd argument
  set e := Nat.gcd d n with he
  have hdpos : 0 < d := Nat.pos_of_ne_zero hg0
  have hdn : d < n := by omega
  have hepos : 0 < e := Nat.gcd_pos_of_pos_left _ hdpos
  have hele : e ≤ d := Nat.gcd_le_left _ hdpos
  have hedvd : e ∣ n := Nat.gcd_dvd_right _ _
  obtain ⟨k, hk⟩ := hedvd
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · interval_cases k <;> nlinarith
    · exact h2
  have hgcd := Nat.gcd_eq_gcd_ab d n
  set β : K := c1 ^ (Nat.gcdA d n) * b ^ (Nat.gcdB d n) with hβ
  have hαe : α ^ e = algebraMap K L β := by
    have : α ^ (e : ℤ) = algebraMap K L β := by
      rw [he, hgcd, zpow_add₀ hα0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hc1, hαn,
        hβ, map_mul, map_zpow₀, map_zpow₀]
    simpa using this
  apply hb β k hk2
  apply (algebraMap K L).injective
  rw [map_pow, ← hαe, ← pow_mul, ← hk, hαn]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_498644.main := by
  intro K _ _ hroots a ha n hn
  obtain ⟨ζ, hζ⟩ := hroots n (by omega)
  have ha0 : a ≠ 0 := by
    intro h0; exact ha 0 2 le_rfl (by simp [h0])
  have hpoly := OMA.Aux.poly_irred n hn ζ hζ a⁻¹
    (fun c d hd h => ha c⁻¹ d hd (by rw [inv_pow, h, inv_inv]))
  have hprime : Prime (X ^ n - C a⁻¹ : K[X]) := hpoly.prime
  have hI := Ideal.isPrime_span_singleton_of_prime hprime
  have hdisj : Disjoint (Submonoid.powers (X : K[X]) : Set K[X])
      (Ideal.span {(X ^ n - C a⁻¹ : K[X])} : Set K[X]) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hk
    obtain ⟨q, hq⟩ := hprime.dvd_of_dvd_pow hk
    have h0 : q.eval 0 = 0 := by
      have := congrArg (eval 0) hq
      simp only [eval_X, eval_mul, eval_sub, eval_pow, eval_C] at this
      rw [zero_pow (by omega), zero_sub] at this
      rcases mul_eq_zero.mp this.symm with h | h
      · exact absurd (neg_eq_zero.mp h) (inv_ne_zero ha0)
      · exact h
    obtain ⟨r, hr⟩ := (X_dvd_iff (f := q)).mpr (by rwa [coeff_zero_eq_eval_zero])
    have hX : (X : K[X]) * 1 = X * ((X ^ n - C a⁻¹) * r) := by
      rw [mul_one]
      conv_lhs => rw [hq, hr]
      ring
    exact hprime.not_isUnit
      (IsUnit.of_mul_eq_one r (mul_left_cancel₀ X_ne_zero hX).symm)
  have hmap := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (X : K[X]))
    (LaurentPolynomial K) _ hI hdisj
  rw [Ideal.map_span, Set.image_singleton] at hmap
  have hne : algebraMap K[X] (LaurentPolynomial K) (X ^ n - C a⁻¹) ≠ 0 := by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent]
    intro h
    exact hprime.ne_zero (Polynomial.toLaurent_injective (by rw [h, map_zero]))
  have hp' := (Ideal.span_singleton_prime hne).mp hmap
  have heq : (1 - LaurentPolynomial.C a * LaurentPolynomial.T (n : ℤ) : LaurentPolynomial K)
      = (-LaurentPolynomial.C a) * algebraMap K[X] (LaurentPolynomial K) (X ^ n - C a⁻¹) := by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, map_sub, Polynomial.toLaurent_X_pow,
      Polynomial.toLaurent_C, mul_sub, neg_mul, neg_mul, sub_neg_eq_add, ← map_mul,
      mul_inv_cancel₀ ha0, map_one]
    ring
  rw [heq, irreducible_isUnit_mul]
  · exact hp'.irreducible
  · refine IsUnit.neg ?_
    exact (IsUnit.of_mul_eq_one (LaurentPolynomial.C a⁻¹)
      (by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]))
