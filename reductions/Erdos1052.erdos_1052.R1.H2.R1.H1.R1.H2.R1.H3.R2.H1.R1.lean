import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1
-- Credit: @lastmjs
--
-- Write a = v2(n) and e = v5(n). Under the step's hypotheses every prime q | n other than 2 and 5
-- has ¬ 3 ∣ q + 1. Proved below, with no further assumption:
--   * not_both_odd: a and e are not both odd (3 would divide n twice);
--   * not_four_dvd (Fermat lemma): 4 ∤ a. Otherwise 2^(2^s) + 1 with s = v2(a) ≥ 2 divides
--     2^a + 1 | 2n; it is 2 mod 3 and 2 mod 5, so it has a prime factor r = 2 mod 3, r ≠ 5;
--   * odd_two_exponent_divisors: if a is odd, no divisor d of a is 5 mod 6 (then (2^d+1)/3 = 2 mod 3);
--   * odd_five_exponent_divisors: if e is odd, no divisor d of e is 5 mod 6 (then (5^d+1)/6 = 2 mod 3).
-- So the step splits into H1 (a odd, e even) and H2 (a = 2 mod 4, e odd), each with these
-- restrictions. This removes every 2-adic case 4 | a at once, including all r ≥ 33 that the
-- hypothesis list of the step does not cover.
-- Author: claude-code (claude-opus-5-5) for @lastmjs.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1

/-- Case a odd: then e is even and no divisor of a is 5 mod 6. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 10 ≠ 5 → padicValNat 2 n % 14 ≠ 7 →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    Odd (padicValNat 2 n) → Even (n.factorization 5) →
    (∀ d, d ∣ padicValNat 2 n → d % 6 ≠ 5) →
    padicValNat 2 n ≤ A

/-- Case a = 2 mod 4: then e is odd, e = 1 mod 6, and no divisor of e is 5 mod 6. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    n.factorization 5 % 6 = 1 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 6 ≠ 5 →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    padicValNat 2 n % 4 = 2 →
    (∀ d, d ∣ n.factorization 5 → d % 6 ≠ 5) →
    padicValNat 2 n ≤ A

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- A number that is 2 mod 3 has a prime factor that is 2 mod 3. -/
theorem exists_prime_two_mod_three : ∀ N : ℕ, N % 3 = 2 → ∃ r, r.Prime ∧ r ∣ N ∧ r % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by rintro rfl; norm_num at hN
    have hp := Nat.minFac_prime hN1
    obtain ⟨M, hM⟩ := Nat.minFac_dvd N
    have hp3 : N.minFac % 3 = 0 ∨ N.minFac % 3 = 1 ∨ N.minFac % 3 = 2 := by omega
    rcases hp3 with h0 | h1 | h2
    · exfalso
      have h3 : 3 ∣ N.minFac := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
      rw [hM, ← this] at hN; simp [Nat.mul_mod_right] at hN
    · have hM3 : M % 3 = 2 := by
        rw [hM, Nat.mul_mod, h1] at hN; simpa using hN
      have hMlt : M < N := by
        have hM0 : M ≠ 0 := by rintro rfl; norm_num at hM3
        rw [hM]
        have := hp.two_le
        nlinarith [Nat.pos_of_ne_zero hM0]
      obtain ⟨r, hr, hrM, hr3⟩ := ih M hMlt hM3
      exact ⟨r, hr, hM ▸ dvd_mul_of_dvd_right hrM _, hr3⟩
    · exact ⟨N.minFac, hp, Nat.minFac_dvd N, h2⟩

/-- The factor `1 + p ^ v_p(n)` divides `2 n`. -/
theorem factor_dvd {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors) :
    p ^ n.factorization p + 1 ∣ 2 * n := by
  rw [← prod_eq_two_mul h, add_comm]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp

/-- A prime `r = 2 mod 3`, `r ≠ 2, 5`, dividing `2 n` contradicts the hypothesis on `n`. -/
theorem no_bad_prime {n r : ℕ} (hn0 : n ≠ 0)
    (hq : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1)
    (hr : r.Prime) (hr3 : r % 3 = 2) (hr2 : r ≠ 2) (hr5 : r ≠ 5) (hdvd : r ∣ 2 * n) : False := by
  have hrn : r ∣ n := by
    rcases (Nat.Prime.dvd_mul hr).mp hdvd with h' | h'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h') hr2
    · exact h'
  exact hq r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩) hr2 hr5 (by omega)

/-- The exponents of 2 and 5 are not both odd. -/
theorem not_both_odd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hsq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (h5 : 5 ∣ n) (h2 : 2 ∣ n)
    (ha : Odd (n.factorization 2)) (he : Odd (n.factorization 5)) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hm2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have hm5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn0⟩
  have hsub : ({2, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
  rw [prod_eq_two_mul h, Finset.prod_pair (by norm_num)] at hprod
  obtain ⟨k, hk⟩ := ha
  obtain ⟨j, hj⟩ := he
  have h3a : 3 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [hk]; apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  have h3e : 3 ∣ 1 + 5 ^ n.factorization 5 := by
    rw [hj]; apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  have h9 : 3 ^ 2 ∣ 2 * n := dvd_trans (by rw [sq]; exact mul_dvd_mul h3a h3e) hprod
  have h9n : 3 ^ 2 ∣ n := by
    have hcop : Nat.Coprime (3 ^ 2) 2 := by norm_num
    exact hcop.dvd_of_dvd_mul_left h9
  have := (hsq 3).mp ⟨Nat.prime_three, by norm_num, h9n⟩
  norm_num at this

/-- Fermat lemma: `4` does not divide the exponent of `2`. -/
theorem not_four_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hq : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) :
    ¬ 4 ∣ n.factorization 2 := by
  intro h4
  have hn0 : n ≠ 0 := h.2.ne'
  set a := n.factorization 2 with ha
  have ha0 : 0 < a := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).mp h2
  obtain ⟨s, t, ht, hst⟩ : ∃ s t, Odd t ∧ a = 2 ^ s * t := by
    refine ⟨a.factorization 2, a / 2 ^ a.factorization 2, ?_, ?_⟩
    · exact Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.not_dvd_ordCompl Nat.prime_two ha0.ne'))
    · exact (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
  have hs : 2 ≤ s := by
    have h4' : 2 ^ 2 ∣ 2 ^ s * t := by rw [← hst]; simpa using h4
    have hcop : Nat.Coprime (2 ^ 2) t := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ht)
    have := hcop.dvd_of_dvd_mul_right h4'
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp this
  set F := 2 ^ 2 ^ s + 1 with hF
  have hFdvd : F ∣ 2 ^ a + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow (2 ^ 2 ^ s) 1 ht
    rw [one_pow, ← pow_mul] at this
    rw [hst]; exact this
  have hfac : 2 ^ a + 1 ∣ 2 * n :=
    factor_dvd h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩)
  have hF3 : F % 3 = 2 := by
    have : 2 ^ 2 ^ s % 3 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k, 2 ^ s = 2 * k := ⟨2 ^ (s - 1), by
        rw [← pow_succ']; congr 1; omega⟩
      rw [hk, pow_mul, Nat.pow_mod]; norm_num
    omega
  have hF5 : F % 5 = 2 := by
    have : 2 ^ 2 ^ s % 5 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k, 2 ^ s = 4 * k := ⟨2 ^ (s - 2), by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega⟩
      rw [hk, pow_mul, Nat.pow_mod]; norm_num
    omega
  obtain ⟨r, hr, hrF, hr3⟩ := exists_prime_two_mod_three F hF3
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hev : 2 ∣ 2 ^ 2 ^ s := dvd_pow_self 2 (by positivity)
    have := (Nat.dvd_add_right hev).mp hrF
    norm_num at this
  have hr5 : r ≠ 5 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hrF
    omega
  exact no_bad_prime hn0 hq hr hr3 hr2 hr5 (dvd_trans hrF (dvd_trans hFdvd hfac))

/-- `m / d` is odd when `m` is odd and `d ∣ m`. -/
theorem odd_div_of_odd {m d : ℕ} (hm : Odd m) (hd : d ∣ m) : Odd (m / d) := by
  obtain ⟨k, hk⟩ := hd
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp at hk; subst hk; exact absurd hm (by decide)
    · exact h0
  rw [hk, Nat.mul_div_cancel_left _ hd0]
  rw [hk] at hm
  exact (Nat.odd_mul.mp hm).2

/-- If `a = v2(n)` is odd, no divisor of `a` is 5 mod 6. -/
theorem odd_two_exponent_divisors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hq : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1)
    (ha : Odd (n.factorization 2)) : ∀ d, d ∣ n.factorization 2 → d % 6 ≠ 5 := by
  intro d hd hd6
  have hn0 : n ≠ 0 := h.2.ne'
  set a := n.factorization 2 with haa
  have hdiv : 2 ^ d + 1 ∣ 2 ^ a + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow (2 ^ d) 1 (odd_div_of_odd ha hd)
    rwa [one_pow, ← pow_mul, Nat.mul_div_cancel' hd] at this
  have hfac : 2 ^ a + 1 ∣ 2 * n :=
    factor_dvd h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩)
  -- 2^d + 1 = 6 mod 9, so (2^d+1)/3 = 2 mod 3
  have h9 : (2 ^ d + 1) % 9 = 6 := by
    have : d = 6 * (d / 6) + 5 := by omega
    rw [this, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]; norm_num
  obtain ⟨M, hM⟩ : 3 ∣ 2 ^ d + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hM3 : M % 3 = 2 := by omega
  obtain ⟨r, hr, hrM, hr3⟩ := exists_prime_two_mod_three M hM3
  have hrd : r ∣ 2 ^ d + 1 := hM ▸ dvd_mul_of_dvd_right hrM 3
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hev : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
    have := (Nat.dvd_add_right hev).mp hrd
    norm_num at this
  have hr5 : r ≠ 5 := by
    rintro rfl
    have h5 : 5 ∣ 2 ^ a + 1 := dvd_trans hrd hdiv
    have hr4 : a % 4 = 1 ∨ a % 4 = 3 := by obtain ⟨k, hk⟩ := ha; omega
    have hsplit : 2 ^ a = 16 ^ (a / 4) * 2 ^ (a % 4) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
    have := Nat.mod_eq_zero_of_dvd h5
    rw [hsplit, Nat.add_mod, Nat.mul_mod, Nat.pow_mod] at this
    rcases hr4 with h' | h' <;> rw [h'] at this <;> norm_num at this
  exact no_bad_prime hn0 hq hr hr3 hr2 hr5 (dvd_trans hrd (dvd_trans hdiv hfac))

/-- If `e = v5(n)` is odd, no divisor of `e` is 5 mod 6. -/
theorem odd_five_exponent_divisors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h5 : 5 ∣ n)
    (hq : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1)
    (he : Odd (n.factorization 5)) : ∀ d, d ∣ n.factorization 5 → d % 6 ≠ 5 := by
  intro d hd hd6
  have hn0 : n ≠ 0 := h.2.ne'
  set e := n.factorization 5 with hee
  have hdiv : 5 ^ d + 1 ∣ 5 ^ e + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow (5 ^ d) 1 (odd_div_of_odd he hd)
    rwa [one_pow, ← pow_mul, Nat.mul_div_cancel' hd] at this
  have hfac : 5 ^ e + 1 ∣ 2 * n :=
    factor_dvd h (Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn0⟩)
  -- 5^d + 1 = 12 mod 18 and = 2 mod 4, so 5^d + 1 = 6 M with M odd and M = 2 mod 3
  have h18 : (5 ^ d + 1) % 36 = 30 := by
    have : d = 6 * (d / 6) + 5 := by omega
    rw [this, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]; norm_num
  obtain ⟨M, hM⟩ : 6 ∣ 5 ^ d + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hM3 : M % 3 = 2 := by omega
  have hModd : M % 2 = 0 → False := by intro hm; omega
  obtain ⟨r, hr, hrM, hr3⟩ := exists_prime_two_mod_three M hM3
  have hrd : r ∣ 5 ^ d + 1 := hM ▸ dvd_mul_of_dvd_right hrM 6
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact hModd (Nat.mod_eq_zero_of_dvd hrM)
  have hr5 : r ≠ 5 := by
    rintro rfl
    have hev : 5 ∣ 5 ^ d := dvd_pow_self 5 (by omega)
    have := (Nat.dvd_add_right hev).mp hrd
    norm_num at this
  exact no_bad_prime hn0 hq hr hr3 hr2 hr5 (dvd_trans hrd (dvd_trans hdiv hfac))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n h hsq h41 h6 hlist h63 h65 h105 h147 hr hodd hsub hq
  have hn0 : n ≠ 0 := h.2.ne'
  have h2 : 2 ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  have h5 : 5 ∣ n :=
    (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hn0).mpr (by omega)
  have hpv : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  rcases Nat.even_or_odd (n.factorization 2) with ha | ha
  · -- a even: e odd, and 4 ∤ a
    have he : Odd (n.factorization 5) := by
      rcases hodd with h' | h'
      · rw [hpv] at h'; exact absurd ha (Nat.not_even_iff_odd.mpr h')
      · exact h'
    have h4 := not_four_dvd h h2 hq
    have hmod : padicValNat 2 n % 4 = 2 := by
      rw [hpv]; obtain ⟨k, hk⟩ := ha; omega
    exact le_trans (hA2 n h hsq h41 (h6 he) hlist h63 h65 hsub hq hmod
      (odd_five_exponent_divisors h h5 hq he)) (le_max_right _ _)
  · -- a odd: e even
    have he : Even (n.factorization 5) := by
      rcases Nat.even_or_odd (n.factorization 5) with h' | h'
      · exact h'
      · exact (not_both_odd h hsq h5 h2 ha h').elim
    have hdiv := odd_two_exponent_divisors h h2 hq ha
    rw [← hpv] at ha hdiv
    exact le_trans (hA1 n h hsq h41 hlist h105 h147 hsub hq ha he hdiv) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1
