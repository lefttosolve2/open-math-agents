import OMAStatements.S_mo_297329
import Mathlib

/-!
# No cyclotomic polynomial has exactly four terms

The claim fails at `k = 4`: the set of `n` with `Φ_n` having four terms is empty.

* `reverse_cyclotomic`: for `n ≥ 2` the polynomial `Φ_n` is self-reciprocal. Indeed `Φ_n` is the
  minimal polynomial of `ζ⁻¹` for a primitive `n`-th root of unity `ζ`, the reversed polynomial
  vanishes at `ζ⁻¹`, so `Φ_n` divides it; both are monic of the same degree.
* For `n ≥ 3` the degree `φ(n) = 2m` is even, and `i ↦ 2m - i` is an involution on the support
  whose only possible fixed point is `m`. A support of even size therefore misses `m`
  (`mid_zero`), and then the coefficients pair up, so `Φ_n(1)` is even (`eval_even`).
* `Φ_n(1)` is `1` unless `n` is a prime power `q^k`, where it is `q`. So `q = 2`, and
  `Φ_n = X^(2^j) + 1` has two terms, not four (`no_four`).
-/

namespace OMA.B297329

open Polynomial

theorem reverse_cyclotomic (n : ℕ) (hn : 2 ≤ n) :
    (cyclotomic n ℤ).reverse = cyclotomic n ℤ := by
  have hpos : 0 < n := by omega
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n :=
    ⟨_, Complex.isPrimitiveRoot_exp n (by omega)⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h1 : aeval ζ (cyclotomic n ℤ) = 0 := by
    rw [cyclotomic_eq_minpoly hζ hpos]
    exact minpoly.aeval ℤ ζ
  have h2 : aeval ζ⁻¹ (cyclotomic n ℤ).reverse = 0 := by
    haveI : Invertible ζ := invertibleOfNonzero hζ0
    have h3 := (eval₂_reverse_eq_zero_iff (algebraMap ℤ ℂ) ζ (cyclotomic n ℤ)).mpr
      (by rw [← aeval_def]; exact h1)
    rw [invOf_eq_inv] at h3
    rw [aeval_def]
    exact h3
  have hdvd : cyclotomic n ℤ ∣ (cyclotomic n ℤ).reverse := by
    have h4 := minpoly.isIntegrallyClosed_dvd (hζ.inv.isIntegral hpos) h2
    rwa [← cyclotomic_eq_minpoly hζ.inv hpos] at h4
  have hc0 : (cyclotomic n ℤ).coeff 0 = 1 := cyclotomic_coeff_zero ℤ (by omega)
  have htd : (cyclotomic n ℤ).natTrailingDegree = 0 :=
    Nat.le_zero.mp (natTrailingDegree_le_of_ne_zero (by rw [hc0]; exact one_ne_zero))
  have hmonic : (cyclotomic n ℤ).reverse.Monic := by
    rw [Monic, reverse_leadingCoeff, trailingCoeff, htd, hc0]
  exact eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic n ℤ) hmonic hdvd
    (reverse_natDegree_le _)

theorem coeff_symm (n : ℕ) (hn : 2 ≤ n) (i : ℕ) (hi : i ≤ n.totient) :
    (cyclotomic n ℤ).coeff (n.totient - i) = (cyclotomic n ℤ).coeff i := by
  have h := coeff_reverse (cyclotomic n ℤ) i
  rw [reverse_cyclotomic n hn, natDegree_cyclotomic, revAt_le hi] at h
  exact h.symm

theorem mid_zero (n m : ℕ) (hn : 2 ≤ n) (hm : n.totient = m + m)
    (hcard : (cyclotomic n ℤ).support.card = 4) : (cyclotomic n ℤ).coeff m = 0 := by
  by_contra hne
  have h0 : m ∈ (cyclotomic n ℤ).support := mem_support_iff.mpr hne
  have hle : ∀ i ∈ (cyclotomic n ℤ).support, i ≤ n.totient := by
    intro i hi
    have h := supp_subset_range_natDegree_succ hi
    rw [natDegree_cyclotomic, Finset.mem_range] at h
    omega
  have hsum : ∑ _i ∈ (cyclotomic n ℤ).support.erase m, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun i _ => n.totient - i) ?_ ?_ ?_ ?_
    · intro i _
      decide
    · intro i hi _ hfix
      rw [Finset.mem_erase] at hi
      have h := hle i hi.2
      exact hi.1 (by omega)
    · intro i hi
      rw [Finset.mem_erase] at hi ⊢
      have h := hle i hi.2
      refine ⟨by omega, ?_⟩
      rw [mem_support_iff, coeff_symm n hn i h]
      exact mem_support_iff.mp hi.2
    · intro i hi
      rw [Finset.mem_erase] at hi
      have h := hle i hi.2
      omega
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have heven : Even ((cyclotomic n ℤ).support.erase m).card :=
    ZMod.natCast_eq_zero_iff_even.mp hsum
  rw [Finset.card_erase_of_mem h0, hcard] at heven
  exact absurd heven (by decide)

theorem eval_even (n m : ℕ) (hn : 2 ≤ n) (hm : n.totient = m + m)
    (hmid : (cyclotomic n ℤ).coeff m = 0) :
    ((eval 1 (cyclotomic n ℤ) : ℤ) : ZMod 2) = 0 := by
  rw [eval_eq_sum_range, natDegree_cyclotomic]
  push_cast
  simp only [one_pow, mul_one]
  refine Finset.sum_involution (fun i _ => n.totient - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [coeff_symm n hn i (by omega)]
    exact CharTwo.add_self_eq_zero _
  · intro i hi hne hfix
    rw [Finset.mem_range] at hi
    have him : i = m := by omega
    rw [him, hmid] at hne
    exact hne Int.cast_zero
  · intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    omega

theorem no_four (n : ℕ) : (cyclotomic n ℤ).support.card ≠ 4 := by
  intro hcard
  rcases Nat.lt_or_ge n 3 with hlt | hge
  · have h1 := card_supp_le_succ_natDegree (cyclotomic n ℤ)
    rw [natDegree_cyclotomic, hcard] at h1
    interval_cases n <;> first | (simp at h1) | (revert h1; decide)
  · obtain ⟨m, hm⟩ := Nat.totient_even (by omega : 2 < n)
    have hmid := mid_zero n m (by omega) hm hcard
    have hev := eval_even n m (by omega) hm hmid
    by_cases hpp : ∃ q k : ℕ, q.Prime ∧ q ^ k = n
    · obtain ⟨q, k, hq, rfl⟩ := hpp
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hge
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        haveI : Fact q.Prime := ⟨hq⟩
        rw [eval_one_cyclotomic_prime_pow] at hev
        have h2 : ((q : ℕ) : ZMod 2) = 0 := by exact_mod_cast hev
        have hdvd : 2 ∣ q := even_iff_two_dvd.mp (ZMod.natCast_eq_zero_iff_even.mp h2)
        have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hdvd).symm
        subst hq2
        have hform : (∑ i ∈ Finset.range 2, ((X : ℤ[X]) ^ 2 ^ j) ^ i) =
            C 1 * X ^ (2 ^ j) + C 1 * X ^ 0 := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, map_one,
            one_mul, zero_add]
          ring
        rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, hform,
          card_support_binomial (by positivity) one_ne_zero one_ne_zero] at hcard
        omega
    · have h1 : eval 1 (cyclotomic n ℤ) = 1 :=
        eval_one_cyclotomic_not_prime_pow (fun {q} hq k hk => hpp ⟨q, k, hq, hk⟩)
      rw [h1] at hev
      first | (simp at hev) | exact absurd hev (by decide)

end OMA.B297329

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297329.main) := by
  intro h
  obtain ⟨n, hn⟩ := (h 4 (by norm_num)).nonempty
  exact OMA.B297329.no_four n hn
