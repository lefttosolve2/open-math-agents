import OMAStatements.S_oeis_a182590

-- Reduction oeis-a182590.R1 of A182590: Number of distinct prime factors of 2^n - 1 of the form k*n + 1.
-- Credit: @para1lel
-- A counterexample yields a prime-square or distinct-semiprime counterexample.

namespace OMA.R_oeis_a182590_R1

private def AllPrimeFactors (n : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ 2 ^ n - 1 → n ∣ r - 1

private theorem mersenne_ne_zero {m : ℕ} (hm : 0 < m) : (2 : ℕ) ^ m - 1 ≠ 0 := by
  have h : (2 : ℕ) ^ 0 < 2 ^ m := (Nat.pow_lt_pow_iff_right (by decide)).2 hm
  simpa using Nat.sub_ne_zero_of_lt (by simpa using h : 1 < (2 : ℕ) ^ m)

private theorem mersenne_dvd_of_dvd {m n : ℕ} (hmn : m ∣ n) :
    (2 : ℕ) ^ m - 1 ∣ 2 ^ n - 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.pow_sub_one_mod_pow_sub_one, Nat.mod_eq_zero_of_dvd hmn]
  simp

private theorem allPrimeFactors_of_card {n : ℕ} (hn : 0 < n)
    (h : OMA.S_oeis_a182590.a n = (2 ^ n - 1).primeFactors.card) : AllPrimeFactors n := by
  intro r hr hd
  unfold OMA.S_oeis_a182590.a at h
  exact Finset.card_filter_eq_iff.mp h r
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
      ((Nat.mem_primeFactorsList_iff_dvd (mersenne_ne_zero hn) hr).mpr hd))

private theorem prod_modEq_one {n : ℕ} {l : List ℕ}
    (h : ∀ r ∈ l, 1 ≡ r [MOD n]) : 1 ≡ l.prod [MOD n] := by
  induction l with
  | nil => exact Nat.ModEq.refl 1
  | cons r l ih =>
      simpa using (h r List.mem_cons_self).mul
        (ih fun t ht => h t (List.mem_cons_of_mem r ht))

private theorem divisor_sub_one {n m d : ℕ} (h : AllPrimeFactors n) (hm : 0 < m)
    (hmn : m ∣ n) (hd : d ∣ 2 ^ m - 1) : n ∣ d - 1 := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (mersenne_ne_zero hm) hd
  rw [← Nat.prod_primeFactorsList hd0]
  apply Nat.ModEq.dvd'
  apply prod_modEq_one
  intro r hr
  have hrp := Nat.prime_of_mem_primeFactorsList hr
  exact Nat.modEq_of_dvd' hrp.one_lt.le
    (h r hrp ((Nat.dvd_of_mem_primeFactorsList hr).trans (hd.trans (mersenne_dvd_of_dvd hmn))))

private theorem odd_of_allPrimeFactors {n : ℕ} (hn : 2 < n) (h : AllPrimeFactors n) :
    n.Coprime 2 := by
  apply Nat.Coprime.symm
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro heven
  have hd := h 3 (by norm_num) (by simpa using mersenne_dvd_of_dvd heven)
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3 - 1) hn) hd

private theorem shifted_exponent {n m : ℕ} (h : AllPrimeFactors n) (hodd : n.Coprime 2)
    (hm : 0 < m) (hmn : m ∣ n) : n ∣ 2 ^ (m - 1) - 1 := by
  have hd := divisor_sub_one h hm hmn (dvd_refl (2 ^ m - 1))
  have he : (2 : ℕ) ^ m - 1 - 1 = 2 * (2 ^ (m - 1) - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Nat.succ_sub_one, pow_succ', Nat.mul_sub]
    omega
  exact hodd.dvd_of_dvd_mul_left (he ▸ hd)

private theorem composite_has_semiprime_divisor {n : ℕ} (hn : 1 < n) (hnp : ¬n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q ∣ n := by
  obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hk1 : k ≠ 1 := by
    intro hk1
    apply hnp
    simpa [hk, hk1] using hp
  obtain ⟨q, hq, r, hr⟩ := Nat.exists_prime_and_dvd hk1
  have hd : p * q ∣ n := ⟨r, by rw [hk, hr, Nat.mul_assoc]⟩
  rcases le_total p q with h | h
  · exact ⟨p, q, hp, hq, h, hd⟩
  · exact ⟨q, p, hq, hp, h, by simpa [Nat.mul_comm] using hd⟩

-- Each row stores a divisor d of 2^p - 1 and the prime factors, with multiplicity,
-- of gcd (2^(p-1) - 1) (d - 1). The divisors are recorded in the Cunningham tables.
private def smallCertificate : ℕ → ℕ × List ℕ
  | 2 => (3, [])
  | 3 => (7, [3])
  | 5 => (31, [3, 5])
  | 7 => (127, [3, 3, 7])
  | 11 => (23, [11])
  | 13 => (8191, [3, 3, 5, 7, 13])
  | 17 => (131071, [3, 5, 17, 257])
  | 19 => (524287, [3, 3, 3, 7, 19, 73])
  | 23 => (47, [23])
  | 29 => (233, [29])
  | 31 => (2147483647, [3, 3, 7, 11, 31, 151, 331])
  | 37 => (223, [3, 37])
  | 41 => (13367, [41])
  | 43 => (431, [43])
  | 47 => (2351, [47])
  | 53 => (6361, [3, 5, 53])
  | 59 => (179951, [59])
  | 61 => (2305843009213693951, [3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321])
  | 67 => (193707721, [3, 3, 67])
  | 71 => (228479, [71])
  | 73 => (439, [3, 73])
  | 79 => (2687, [79])
  | 83 => (167, [83])
  | _ => (1, [])

private theorem smallCertificate_valid {p : ℕ} (hp : p.Prime) (hsmall : p ≤ 83) :
    (smallCertificate p).1 ∣ 2 ^ p - 1 ∧
    Nat.gcd (2 ^ (p - 1) - 1) ((smallCertificate p).1 - 1) = (smallCertificate p).2.prod ∧
    ∀ r ∈ (smallCertificate p).2, Nat.Prime r := by
  have hp2 := hp.two_le
  interval_cases p <;> norm_num at hp <;>
    norm_num [smallCertificate, List.prod_cons, List.mem_cons, or_imp, forall_and]

private theorem smallMixedCandidates {p q : ℕ} (hp : p.Prime) (hsmall : p ≤ 83)
    (hpq : p < q) (hq : q ∈ (smallCertificate p).2) :
    (p = 17 ∧ q = 257) ∨ (p = 19 ∧ q = 73) ∨ (p = 31 ∧ q = 151) ∨
    (p = 31 ∧ q = 331) ∨ (p = 61 ∧ q = 151) ∨ (p = 61 ∧ q = 331) ∨
    (p = 61 ∧ q = 1321) := by
  have hp2 := hp.two_le
  interval_cases p <;> norm_num at hp <;>
    norm_num [smallCertificate] at hq <;> norm_num <;> omega

-- A divisor of 2^q - 1 violates the required congruence modulo p in each residual pair.
private theorem smallMixedImpossible {n p q : ℕ} (h : AllPrimeFactors n) (hodd : n.Coprime 2)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hsmall : p ≤ 83) (hd : p * q ∣ n) : False := by
  have hpn : p ∣ n := (dvd_mul_right p q).trans hd
  have hqn : q ∣ n := (dvd_mul_left q p).trans hd
  obtain ⟨hcert, hgcd, hprimes⟩ := smallCertificate_valid hp hsmall
  have hcommon := Nat.dvd_gcd (hqn.trans (shifted_exponent h hodd hp.pos hpn))
    (hqn.trans (divisor_sub_one h hp.pos hpn hcert))
  have hmem := mem_list_primes_of_dvd_prod hq.prime (fun r hr => (hprimes r hr).prime)
    (hgcd ▸ hcommon)
  have hd331 : (16937389168607 : ℕ) ∣ 2 ^ 331 - 1 := by
    rw [show 331 = 16 * 20 + 11 by rfl, pow_add, pow_mul]
    decide
  have bad (d : ℕ) (hdq : d ∣ 2 ^ q - 1) (hdp : ¬p ∣ d - 1) : False :=
    hdp (hpn.trans (divisor_sub_one h hq.pos hqn hdq))
  rcases smallMixedCandidates hp hsmall hpq hmem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · apply bad 1155685395246619182673033 _ (by norm_num)
    rw [show 257 = 16 * 16 + 1 by rfl, pow_add, pow_mul]
    decide
  · exact bad 2298041 (by norm_num) (by norm_num)
  · exact bad 18121 (by norm_num) (by norm_num)
  · exact bad 16937389168607 hd331 (by norm_num)
  · exact bad 18121 (by norm_num) (by norm_num)
  · exact bad 16937389168607 hd331 (by norm_num)
  · apply bad 7927 _ (by norm_num)
    rw [show 1321 = 7 * 188 + 5 by rfl, pow_add, pow_mul]
    decide

private theorem largeWieferich {p : ℕ} (hp : p.Prime)
    (h : p ^ 2 ∣ 2 ^ (p - 1) - 1) : 83 < p := by
  by_contra! hsmall
  have hp2 := hp.two_le
  interval_cases p <;> norm_num at hp <;> norm_num at h

/-- It remains to rule out squares of base-2 Wieferich primes above 83. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 83 < p → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    ∃ r : ℕ, r.Prime ∧ r ∣ 2 ^ (p ^ 2) - 1 ∧ ¬p ^ 2 ∣ r - 1

/-- It remains to rule out distinct primes above 83 satisfying both reciprocal congruences. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 83 < p → p < q →
    q ∣ 2 ^ (p - 1) - 1 → p ∣ 2 ^ (q - 1) - 1 →
    ∃ r : ℕ, r.Prime ∧ r ∣ 2 ^ (p * q) - 1 ∧ ¬p * q ∣ r - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182590.main := by
  intro h1 h2 n hn hcard
  by_contra hnp
  have hn3 : 2 < n := by
    by_contra! hn2
    have h : n = 2 := by omega
    exact hnp (h ▸ Nat.prime_two)
  have hall := allPrimeFactors_of_card (by omega) hcard
  have hodd := odd_of_allPrimeFactors hn3 hall
  obtain ⟨p, q, hp, hq, hpq, hd⟩ := composite_has_semiprime_divisor hn hnp
  have hpn : p ∣ n := (dvd_mul_right p q).trans hd
  have hqn : q ∣ n := (dvd_mul_left q p).trans hd
  have hexp := shifted_exponent hall hodd hp.pos hpn
  rcases hpq.eq_or_lt with rfl | hpq
  · rw [← pow_two] at hd
    have hw := hd.trans hexp
    obtain ⟨r, hr, hrd, hrn⟩ := h1 p hp (largeWieferich hp hw) hw
    exact hrn (hd.trans (hall r hr (hrd.trans (mersenne_dvd_of_dvd hd))))
  · have hlarge : 83 < p := lt_of_not_ge fun hsmall =>
      smallMixedImpossible hall hodd hp hq hpq hsmall hd
    obtain ⟨r, hr, hrd, hrn⟩ := h2 p q hp hq hlarge hpq (hqn.trans hexp)
      (hpn.trans (shifted_exponent hall hodd hq.pos hqn))
    exact hrn (hd.trans (hall r hr (hrd.trans (mersenne_dvd_of_dvd hd))))

end OMA.R_oeis_a182590_R1
