import OMAReductions.R_oeis_a357039_R1

/-!
# Proof of `oeis-a357039.R1.H1`: solutions of `x' = 2n` for `2 ≤ n ≤ 100`

For any prime `p`, the arithmetic derivative satisfies `ad (p * p) = 2 * p`, and for distinct
primes `p ≠ q`, `ad (p * q) = p + q`. Thus any Goldbach decomposition `2 * n = p + q` yields
an explicit witness `x = p * q` with `ad x = 2 * n`. We verify all `n ∈ {2, ..., 100}`.
-/

private lemma ad_prime_sq {p : ℕ} (hp : p.Prime) :
    OMA.S_oeis_a357039.ad (p * p) = 2 * p := by
  unfold OMA.S_oeis_a357039.ad
  have hsq : p * p = p ^ 2 := (sq p).symm
  rw [hsq, Nat.primeFactors_pow p (by decide : 2 ≠ 0), hp.primeFactors, Finset.sum_singleton]
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
  rw [sq, Nat.mul_div_cancel _ hp.pos]
  ring

private lemma ad_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    OMA.S_oeis_a357039.ad (p * q) = p + q := by
  unfold OMA.S_oeis_a357039.ad
  have hpf : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    rfl
  rw [hpf, Finset.sum_pair hpq]
  have hfp : (p * q).factorization p = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply, hp.factorization_self,
      hq.factorization, Finsupp.single_eq_of_ne hpq, add_zero]
  have hfq : (p * q).factorization q = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply, hq.factorization_self,
      hp.factorization, Finsupp.single_eq_of_ne hpq.symm, zero_add]
  rw [hfp, hfq, mul_one, mul_one, Nat.mul_div_cancel_left q hp.pos, Nat.mul_div_cancel p hq.pos]
  ring

theorem OMA.solution : OMA.R_oeis_a357039_R1.H1 := by
  intro n hn h2
  interval_cases n
  · exact ⟨2 * 2, by rw [ad_prime_sq (by norm_num)]⟩
  · exact ⟨3 * 3, by rw [ad_prime_sq (by norm_num)]⟩
  · exact ⟨3 * 5, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 7, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 7, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 11, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 13, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 13, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 17, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 19, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 19, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 23, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 23, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 23, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 29, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 31, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 31, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 31, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 37, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 37, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 41, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 43, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 43, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 47, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 47, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 47, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 53, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 53, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 53, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 59, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 61, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 61, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 61, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 67, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 67, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 71, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 73, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 73, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 73, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 79, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 79, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 83, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 83, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 83, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 89, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 89, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 89, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨19 * 79, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 97, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 97, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 101, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 103, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 103, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 107, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 109, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 109, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 113, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 113, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 113, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨13 * 109, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨11 * 113, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨13 * 113, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨19 * 109, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 127, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 127, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 131, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 131, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 131, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 137, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 139, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 139, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 139, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨11 * 137, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨11 * 139, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 149, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 151, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 151, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 151, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 157, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 157, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 157, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 163, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 163, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 167, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 167, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 167, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 173, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 173, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 173, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 179, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 181, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 181, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 181, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨11 * 179, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨11 * 181, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 191, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 193, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 193, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 197, by rw [ad_prime_mul (by norm_num) (by norm_num) (by norm_num)]⟩
