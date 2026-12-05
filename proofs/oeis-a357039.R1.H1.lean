import OMAReductions.R_oeis_a357039_R1

open OMA.S_oeis_a357039

lemma ad_prime_sq {p : ℕ} (hp : p.Prime) : ad (p ^ 2) = 2 * p := by
  unfold ad
  have hsup : (p ^ 2).primeFactors = {p} := Nat.primeFactors_prime_pow (by decide +kernel : 2 ≠ 0) hp
  rw [hsup, Finset.sum_singleton]
  have hdiv : p ^ 2 / p = p := by
    rw [pow_two, Nat.mul_div_left p hp.pos]
  have hval : (p ^ 2).factorization p = 2 := by
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  rw [hdiv, hval]
  omega

lemma ad_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ad (p * q) = p + q := by
  unfold ad
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  have hsup : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    simp
  have hfp : (p * q).factorization p = 1 := by
    rw [Nat.factorization_mul_of_coprime hcop, hp.factorization, hq.factorization]
    simp [Finsupp.add_apply, hne]
  have hfq : (p * q).factorization q = 1 := by
    rw [Nat.factorization_mul_of_coprime hcop, hp.factorization, hq.factorization]
    simp [Finsupp.add_apply, hne.symm]
  rw [hsup, Finset.sum_pair hne, hfp, hfq, Nat.mul_div_right q hp.pos, Nat.mul_div_left p hq.pos,
    Nat.mul_one, Nat.mul_one]
  omega

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a357039_R1.H1 := by
  intro n hle hge
  interval_cases n
  · exact ⟨2 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · exact ⟨3 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨3 * 5, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨5 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨5 * 7, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨7 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨3 * 13, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨5 * 13, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 17, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨11 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨5 * 19, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨13 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨5 * 23, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨7 * 23, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 29, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨17 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨5 * 31, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨19 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨3 * 37, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨5 * 37, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 41, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨23 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨5 * 43, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 47, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨5 * 47, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨7 * 47, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 53, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨29 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨7 * 53, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨31 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨3 * 61, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨5 * 61, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨7 * 61, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 67, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨5 * 67, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨37 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨3 * 73, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨5 * 73, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨7 * 73, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨41 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨5 * 79, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨43 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨5 * 83, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨7 * 83, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 89, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨47 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨7 * 89, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨19 * 79, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 97, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨5 * 97, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 101, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨53 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨5 * 103, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 107, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 109, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨5 * 109, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 113, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨59 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨7 * 113, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨61 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨11 * 113, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨13 * 113, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨19 * 109, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 127, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨5 * 127, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨67 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨5 * 131, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨7 * 131, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 137, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨71 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨5 * 139, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨73 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨11 * 137, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨11 * 139, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 149, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 151, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨5 * 151, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨79 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨3 * 157, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨5 * 157, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨7 * 157, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨83 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨5 * 163, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 167, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨5 * 167, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨7 * 167, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 173, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨89 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨7 * 173, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 179, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 181, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨5 * 181, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨7 * 181, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨11 * 179, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨11 * 181, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · exact ⟨97 ^ 2, ad_prime_sq (by decide +kernel)⟩
  · refine ⟨3 * 193, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨5 * 193, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  · refine ⟨3 * 197, ?_⟩
    rw [ad_two_primes (by decide +kernel) (by decide +kernel) (by decide +kernel)]