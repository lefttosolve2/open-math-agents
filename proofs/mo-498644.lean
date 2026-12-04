import OMAStatements.S_mo_498644

namespace OMA.X_mo_498644
open Polynomial IntermediateField

theorem irr {K : Type} [Field K] (hi : ∃ i : K, i ^ 2 = -1) {n : ℕ} (hn0 : n ≠ 0) {a : K}
    (ha : ∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, b ^ p ≠ a) :
    Irreducible (X ^ n - C a) := by
  induction n using induction_on_primes generalizing K a with
  | zero => exact absurd rfl hn0
  | one => simpa using irreducible_X_sub_C a
  | prime_mul p n hp IH =>
    rw [mul_comm]
    apply X_pow_mul_sub_C_irreducible
      (X_pow_sub_C_irreducible_of_prime hp (ha p hp (dvd_mul_right _ _)))
    intro E _ _ x hx
    have : IsIntegral K x := not_not.mp fun h ↦ by
      simpa only [degree_zero, degree_X_pow_sub_C hp.pos,
        WithBot.natCast_ne_bot] using congr_arg degree (hx.symm.trans (dif_neg h))
    obtain ⟨i, hi⟩ := hi
    have hn : n ≠ 0 := by rintro rfl; simp at hn0
    refine IH ?_ hn ?_
    · exact ⟨algebraMap K _ i, by rw [← map_pow, hi, map_neg, map_one]⟩
    intro q hq hqn b hb
    have hqpn : q ∣ p * n := dvd_mul_of_dvd_right hqn p
    have hnorm : (Algebra.norm K b) ^ q = (-1) ^ p * (-a) := by
      rw [← map_pow, hb, ← adjoin.powerBasis_gen this,
        Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
      simp [minpoly_gen, hx, hp.ne_zero.symm]
    rcases hp.eq_two_or_odd' with rfl | hpodd
    · rcases hq.eq_two_or_odd' with rfl | hqodd
      · apply ha 2 Nat.prime_two hqpn (i * Algebra.norm K b)
        rw [mul_pow, hi, hnorm]; ring
      · apply ha q hq hqpn (-(Algebra.norm K b))
        rw [hqodd.neg_pow, hnorm]; ring
    · apply ha q hq hqpn (Algebra.norm K b)
      rw [hnorm, hpodd.neg_one_pow]; ring

end OMA.X_mo_498644

open OMA.X_mo_498644 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_498644.main := by
  intro K _ _ hroots a ha n hn
  have ha0 : a ≠ 0 := by
    rintro rfl; exact ha 0 2 le_rfl (by ring)
  obtain ⟨ζ, hζ⟩ := hroots 4 (by norm_num)
  have hi : ∃ i : K, i ^ 2 = -1 := by
    refine ⟨ζ, ?_⟩
    have h4 : ζ ^ 4 = 1 := hζ.pow_eq_one
    have h2 : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by ring_nf; rw [h4]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h2
    · exact eq_neg_of_add_eq_zero_left h
  have hP : Irreducible (X ^ n - C a⁻¹ : K[X]) := by
    apply irr hi (by omega)
    intro p hp _ b hb
    apply ha b⁻¹ p hp.two_le
    rw [inv_pow, hb, inv_inv]
  have hQ : (1 - C a * X ^ n : K[X]) = C (-a) * (X ^ n - C a⁻¹) := by
    have h1 : C (-a) * C a⁻¹ = (-1 : K[X]) := by
      rw [← C_mul, neg_mul, mul_inv_cancel₀ ha0, C_neg, C_1]
    rw [mul_sub, h1, C_neg]; ring
  have hQirr : Irreducible (1 - C a * X ^ n : K[X]) := by
    rw [hQ]
    exact (irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr ha0)))).mpr hP
  have hQp : Prime (1 - C a * X ^ n : K[X]) := hQirr.prime
  have hQ0 : (1 - C a * X ^ n : K[X]) ≠ 0 := hQp.ne_zero
  have hI : (Ideal.span {(1 - C a * X ^ n : K[X])}).IsPrime :=
    (Ideal.span_singleton_prime hQ0).mpr hQp
  have hd : Disjoint ((Submonoid.powers (X : K[X])) : Set K[X])
      (Ideal.span {(1 - C a * X ^ n : K[X])} : Set K[X]) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hk
    have hX : (1 - C a * X ^ n : K[X]) ∣ X := hQp.dvd_of_dvd_pow hk
    obtain ⟨r, hr⟩ := hX
    have h0 : eval 0 r = 0 := by
      have := congrArg (eval 0) hr
      simp only [eval_X, eval_mul, eval_sub, eval_one, eval_C, eval_pow,
        zero_pow (by omega : n ≠ 0), mul_zero, sub_zero, one_mul] at this
      exact this.symm
    have hXr : X ∣ r := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero]; exact h0)
    obtain ⟨s, rfl⟩ := hXr
    have : (X : K[X]) * 1 = X * ((1 - C a * X ^ n) * s) := by
      calc (X : K[X]) * 1 = X := mul_one _
        _ = (1 - C a * X ^ n) * (X * s) := hr
        _ = X * ((1 - C a * X ^ n) * s) := by ring
    have h1 := mul_left_cancel₀ X_ne_zero this
    exact hQp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨s, h1.symm⟩)
  have hmap := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (X : K[X]))
    (LaurentPolynomial K) _ hI hd
  rw [Ideal.map_span, Set.image_singleton] at hmap
  have hne : algebraMap K[X] (LaurentPolynomial K) (1 - C a * X ^ n) ≠ 0 := by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent]
    intro h
    exact hQ0 (Polynomial.toLaurent_injective (by rw [h, map_zero]))
  have hprime := (Ideal.span_singleton_prime hne).mp hmap
  have := hprime.irreducible
  simpa [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C_mul_X_pow] using this
