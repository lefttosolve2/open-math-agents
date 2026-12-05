import OMAStatements.S_mo_498644
import Mathlib

open Polynomial IntermediateField

universe u

theorem S498644_irr {K : Type u} [Field K] (n : ℕ) (hn : n ≠ 0) (hi : ∃ j : K, j ^ 2 = -1)
    {a : K} (ha : ∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, b ^ p ≠ a) :
    Irreducible (X ^ n - C a) := by
  induction n using induction_on_primes generalizing K a with
  | zero => exact absurd rfl hn
  | one => simpa using irreducible_X_sub_C a
  | prime_mul p n hp IH =>
    rw [mul_comm]
    apply X_pow_mul_sub_C_irreducible
      (X_pow_sub_C_irreducible_of_prime hp (ha p hp (dvd_mul_right _ _)))
    intro E _ _ x hx
    have hint : IsIntegral K x := not_not.mp fun h ↦ by
      simpa only [degree_zero, degree_X_pow_sub_C hp.pos,
        WithBot.natCast_ne_bot] using congr_arg degree (hx.symm.trans (dif_neg h))
    obtain ⟨j, hj⟩ := hi
    apply IH
    · exact fun h => hn (by rw [h, mul_zero])
    · exact ⟨algebraMap K K⟮x⟯ j, by rw [← map_pow, hj, map_neg, map_one]⟩
    · intro q hq hqn b hb
      have hnorm : Algebra.norm K b ^ q = (-1) ^ p * -a := by
        rw [← map_pow, hb, ← adjoin.powerBasis_gen hint,
          Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
        simp [minpoly_gen, hx, hp.ne_zero.symm]
      rcases hp.eq_two_or_odd' with h2 | hodd
      · have h2' : Algebra.norm K b ^ q = -a := by
          rw [hnorm, h2]
          ring
        rcases hq.eq_two_or_odd' with hq2 | hqodd
        · apply ha 2 Nat.prime_two (h2 ▸ dvd_mul_right _ _) (j * Algebra.norm K b)
          rw [hq2] at h2'
          rw [mul_pow, hj, h2']
          ring
        · apply ha q hq (dvd_mul_of_dvd_right hqn p) (-(Algebra.norm K b))
          rw [hqodd.neg_pow, h2', neg_neg]
      · apply ha q hq (dvd_mul_of_dvd_right hqn p) (Algebra.norm K b)
        rw [hnorm, hodd.neg_one_pow]
        ring

theorem S498644_laurent {K : Type} [Field K] (p : K[X]) (hp : Irreducible p)
    (h0 : p.eval 0 ≠ 0) : Irreducible (toLaurent p) := by
  have hprime : Prime p := hp.prime
  have hpX : ∀ k : ℕ, ¬ p ∣ X ^ k := by
    intro k hd
    have hd1 : p ∣ X := hprime.dvd_of_dvd_pow hd
    have hd2 : X ∣ p := (hp.associated_of_dvd irreducible_X hd1).symm.dvd
    exact h0 ((coeff_zero_eq_eval_zero p).symm.trans (X_dvd_iff.mp hd2))
  have hunit : ∀ (q : K[X]) (k : ℕ), q ∣ X ^ k → IsUnit (toLaurent q) := by
    intro q k hd
    refine isUnit_of_dvd_unit (map_dvd toLaurent hd) ?_
    rw [toLaurent_X_pow]
    exact LaurentPolynomial.isUnit_T _
  have hfac : ∀ (g h : LaurentPolynomial K) (u v : ℕ) (g' h' : K[X]),
      toLaurent p = g * h → toLaurent g' = g * LaurentPolynomial.T u →
      toLaurent h' = h * LaurentPolynomial.T v → p ∣ g' → IsUnit h := by
    intro g h u v g' h' hgh hg' hh' hd
    have e : g' * h' = p * X ^ (u + v) := by
      apply toLaurent_injective
      rw [map_mul, map_mul, hg', hh', toLaurent_X_pow, hgh]
      push_cast
      rw [LaurentPolynomial.T_add]
      ring
    obtain ⟨c, rfl⟩ := hd
    have e2 : c * h' = X ^ (u + v) := by
      apply mul_left_cancel₀ hp.ne_zero
      rw [← mul_assoc]
      exact e
    have hu : IsUnit (toLaurent h') := hunit h' (u + v) ⟨c, by rw [← e2, mul_comm]⟩
    rw [hh'] at hu
    exact isUnit_of_mul_isUnit_left hu
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    obtain ⟨k, w', hw'⟩ := LaurentPolynomial.exists_T_pow w
    apply hpX k
    refine ⟨w', ?_⟩
    apply toLaurent_injective
    rw [map_mul, hw', toLaurent_X_pow, ← mul_assoc, hw, one_mul]
  · intro g h hgh
    obtain ⟨u, g', hg'⟩ := LaurentPolynomial.exists_T_pow g
    obtain ⟨v, h', hh'⟩ := LaurentPolynomial.exists_T_pow h
    have e : g' * h' = p * X ^ (u + v) := by
      apply toLaurent_injective
      rw [map_mul, map_mul, hg', hh', toLaurent_X_pow, hgh]
      push_cast
      rw [LaurentPolynomial.T_add]
      ring
    rcases hprime.dvd_or_dvd ⟨X ^ (u + v), e⟩ with hd | hd
    · exact Or.inr (hfac g h u v g' h' hgh hg' hh' hd)
    · exact Or.inl (hfac h g v u h' g' (by rw [hgh, mul_comm]) hh' hg' hd)

theorem OMA.solution : type_of% @OMA.S_mo_498644.main := by
  intro K _ _ hroots a hpow n hn
  have ha0 : a ≠ 0 := fun h => hpow 0 2 le_rfl (by rw [h]; ring)
  obtain ⟨ζ, hζ⟩ := hroots 4 (by norm_num)
  have hj : (ζ ^ 2) ^ 2 = 1 := by
    rw [← pow_mul]
    exact hζ.pow_eq_one
  have hj1 : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hj2 : ζ ^ 2 = -1 := by
    have h : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination hj
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (sub_eq_zero.mp h) hj1
    · exact eq_neg_of_add_eq_zero_left h
  have hirr : Irreducible (X ^ n - C a⁻¹ : K[X]) :=
    S498644_irr n (by omega) ⟨ζ, hj2⟩
      (fun p hp _ b hb => hpow b⁻¹ p hp.two_le (by rw [inv_pow, hb, inv_inv]))
  have hirr2 : Irreducible (C (-a) * (X ^ n - C a⁻¹) : K[X]) :=
    (irreducible_isUnit_mul (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (neg_ne_zero.mpr ha0)))).mpr
      hirr
  have h0 : (C (-a) * (X ^ n - C a⁻¹) : K[X]).eval 0 ≠ 0 := by
    have hn' : n ≠ 0 := by omega
    simp [ha0, hn']
  have hfin := S498644_laurent _ hirr2 h0
  have hC : LaurentPolynomial.C a * LaurentPolynomial.C a⁻¹ = (1 : LaurentPolynomial K) := by
    rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have heq : (1 - LaurentPolynomial.C a * LaurentPolynomial.T (n : ℤ) : LaurentPolynomial K)
      = toLaurent (C (-a) * (X ^ n - C a⁻¹) : K[X]) := by
    rw [map_mul, map_sub, toLaurent_C, toLaurent_X_pow, toLaurent_C, map_neg]
    linear_combination (-1 : LaurentPolynomial K) * hC
  rw [heq]
  exact hfin
