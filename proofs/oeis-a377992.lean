import OMAStatements.S_oeis_a377992
import Mathlib

/-!
OEIS A377992.

By induction the sum of the reciprocals of the first `n` primes is `N / P` in lowest terms, where
`P` is their product, `N' = N p + P` and `P' = P p` at each step, `N ≤ n P` and `P ≤ prime(n)^n`.
So `A024451 n = N`. If `p^p ∣ N` for a prime `p`, then `p ∤ P`, so `p` is not among the first `n`
primes and `p > prime(n) ≥ n + 1`; but then `N ≤ n prime(n)^n < p^(n+1) ≤ p^p`, impossible as
`N > 0`.

For the arithmetic derivative: if `p^(a+1) ∣ x` then `p^a` divides every term `(x / q) v_q(x)`,
hence `D x`; and if `p^p ∣ x` (with `x ≠ 0`) then `p^p ∣ D x`, because for `q = p` either
`v_p(x) = p` supplies the missing factor or `p^(p+1) ∣ x`. So `p^p ∣ x` would give
`p^p ∣ A024451 n`, and `p^3 ∣ x` would give `p^2 ∣ A024451 n`, against squarefreeness.
-/

namespace OMA.A377992

open OMA.S_oeis_a377992

lemma prime_prime (i : ℕ) : (prime i).Prime := Nat.prime_nth_prime _

lemma prime_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : prime i < prime j := by
  unfold prime
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

lemma prime_mono (n : ℕ) : prime n ≤ prime (n + 1) := by
  unfold prime
  exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)

/-- The sum of the reciprocals of the first `n` primes as a reduced fraction. -/
lemma sum_form : ∀ n : ℕ, ∃ N P : ℕ, 0 < P ∧
    (∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / prime i) = (N : ℚ) / (P : ℚ) ∧ Nat.Coprime N P ∧
    (∀ i, 1 ≤ i → i ≤ n → prime i ∣ P) ∧
    (∀ q : ℕ, q.Prime → q ∣ P → ∃ i, 1 ≤ i ∧ i ≤ n ∧ q = prime i) ∧
    N ≤ n * P ∧ P ≤ prime n ^ n ∧ (1 ≤ n → 0 < N) := by
  intro n
  induction n with
  | zero =>
    refine ⟨0, 1, one_pos, by simp, Nat.coprime_one_right 0, fun i h1 h2 => by omega, ?_,
      by simp, by simp, fun h => by omega⟩
    intro q hq hq1
    exact absurd (Nat.dvd_one.1 hq1) hq.one_lt.ne'
  | succ n ih =>
    obtain ⟨N, P, hP, hsum, hcop, hdiv, hprimes, hbound, hPle, -⟩ := ih
    obtain ⟨p, hp⟩ : ∃ p, p = prime (n + 1) := ⟨_, rfl⟩
    have hpp : p.Prime := hp ▸ prime_prime (n + 1)
    have hpP : ¬ p ∣ P := by
      intro hdvd
      obtain ⟨i, hi1, hi2, hi3⟩ := hprimes p hpp hdvd
      have h1 := prime_lt hi1 (by omega : i < n + 1)
      omega
    have hcopP : Nat.Coprime p P := (Nat.Prime.coprime_iff_not_dvd hpp).2 hpP
    refine ⟨N * p + P, P * p, Nat.mul_pos hP hpp.pos, ?_, ?_, ?_, ?_, ?_, ?_,
      fun _ => by positivity⟩
    · rw [Finset.sum_Icc_succ_top (by omega), hsum, ← hp]
      have hP' : (P : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
      have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      push_cast
      rw [div_add_div _ _ hP' hp', mul_one]
    · refine Nat.Coprime.mul_right ?_ ?_
      · exact Nat.coprime_add_self_left.2 (Nat.Coprime.mul_left hcop hcopP)
      · rw [add_comm]
        exact (Nat.coprime_add_mul_right_left P p N).2 hcopP.symm
    · intro i hi1 hi2
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · exact Dvd.dvd.mul_right (hdiv i hi1 (by omega)) p
      · have hi : i = n + 1 := by omega
        rw [hi, ← hp]
        exact Dvd.intro_left P rfl
    · intro q hq hqd
      rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
      · obtain ⟨i, hi1, hi2, hi3⟩ := hprimes q hq h
        exact ⟨i, hi1, by omega, hi3⟩
      · refine ⟨n + 1, by omega, le_refl _, ?_⟩
        rw [← hp]
        exact (Nat.prime_dvd_prime_iff_eq hq hpp).1 h
    · have h1 : N * p ≤ n * P * p := Nat.mul_le_mul_right p hbound
      have h2 : P ≤ P * p := Nat.le_mul_of_pos_right P hpp.pos
      calc N * p + P ≤ n * P * p + P * p := Nat.add_le_add h1 h2
        _ = (n + 1) * (P * p) := by ring
    · rw [← hp, pow_succ]
      have h1 : prime n ≤ p := hp ▸ prime_mono n
      exact Nat.mul_le_mul_right p (le_trans hPle (Nat.pow_le_pow_left h1 n))

lemma A_eq (n N P : ℕ) (hP : 0 < P)
    (hsum : (∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / prime i) = (N : ℚ) / (P : ℚ))
    (hcop : Nat.Coprime N P) : A024451 n = N := by
  unfold A024451
  rw [hsum]
  have h := Rat.num_div_eq_of_coprime (a := (N : ℤ)) (b := (P : ℤ)) (by exact_mod_cast hP)
    (by simpa using hcop)
  have e : ((N : ℤ) : ℚ) / ((P : ℤ) : ℚ) = (N : ℚ) / (P : ℚ) := by
    rw [Int.cast_natCast, Int.cast_natCast]
  rw [← e, h]
  exact Int.natAbs_natCast N

lemma A_pos (n : ℕ) (hn : 1 ≤ n) : 0 < A024451 n := by
  obtain ⟨N, P, hP, hsum, hcop, -, -, -, -, hNpos⟩ := sum_form n
  rw [A_eq n N P hP hsum hcop]
  exact hNpos hn

lemma part1 (n : ℕ) (hn : 1 ≤ n) (p : ℕ) (hp : p.Prime) : ¬ p ^ p ∣ A024451 n := by
  obtain ⟨N, P, hP, hsum, hcop, hdiv, hprimes, hbound, hPle, hNpos⟩ := sum_form n
  rw [A_eq n N P hP hsum hcop]
  intro hdvd
  have hpN : p ∣ N := Dvd.dvd.trans (dvd_pow_self p hp.ne_zero) hdvd
  have hpP : ¬ p ∣ P := by
    intro h
    have h1 := Nat.dvd_gcd hpN h
    rw [hcop.gcd_eq_one] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  have hlt : prime n < p := by
    by_contra hle
    have hle' : p ≤ prime n := Nat.le_of_not_lt hle
    obtain ⟨j, hj⟩ : ∃ j, j = Nat.count Nat.Prime p := ⟨_, rfl⟩
    have hnth : Nat.nth Nat.Prime j = p := by
      rw [hj]
      exact Nat.nth_count hp
    have hjn : j ≤ n - 1 := by
      by_contra hcon
      have h1 : n - 1 < j := Nat.lt_of_not_le hcon
      have h2 : Nat.nth Nat.Prime (n - 1) < Nat.nth Nat.Prime j :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime h1
      rw [hnth] at h2
      unfold prime at hle'
      omega
    have h3 := hdiv (j + 1) (by omega) (by omega)
    unfold prime at h3
    rw [Nat.add_sub_cancel, hnth] at h3
    exact hpP h3
  have hn1 : n + 1 ≤ prime n := by
    have h1 := Nat.add_two_le_nth_prime (n - 1)
    unfold prime
    omega
  have h1 : N < p ^ p := by
    have h2 : n * prime n ^ n < p * p ^ n :=
      Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_left hlt.le n) (Nat.pow_pos hp.pos)
    have h3 : p * p ^ n ≤ p ^ p := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hp.pos (by omega)
    have h4 : N ≤ n * prime n ^ n := le_trans hbound (Nat.mul_le_mul_left n hPle)
    omega
  exact Nat.not_dvd_of_pos_of_lt (hNpos hn) h1 hdvd

/-- A term of `D x` for a prime other than `p` keeps the full power of `p`. -/
lemma term_other (p q x c : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) (hqx : q ∣ x)
    (hpx : p ^ c ∣ x) : p ^ c ∣ x / q := by
  obtain ⟨y, rfl⟩ := hqx
  rw [Nat.mul_div_cancel_left _ hq.pos]
  have hcop : Nat.Coprime (p ^ c) q :=
    Nat.Coprime.pow_left c ((Nat.coprime_primes hp hq).2 (Ne.symm hqp))
  exact hcop.dvd_of_dvd_mul_left hpx

/-- The term for `p` itself loses one factor. -/
lemma term_self (p x c : ℕ) (hp : p.Prime) (hpx : p ^ (c + 1) ∣ x) : p ^ c ∣ x / p := by
  obtain ⟨y, rfl⟩ := hpx
  rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  exact Dvd.intro _ rfl

lemma D_dvd (p x a : ℕ) (hp : p.Prime) (hpx : p ^ (a + 1) ∣ x) : p ^ a ∣ D x := by
  unfold D
  refine Finset.dvd_sum fun q hq => ?_
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqx : q ∣ x := Nat.dvd_of_mem_primeFactors hq
  by_cases h : q = p
  · rw [h]
    exact Dvd.dvd.mul_right (term_self p x a hp hpx) _
  · exact Dvd.dvd.mul_right (Dvd.dvd.trans (pow_dvd_pow p (Nat.le_succ a))
      (term_other p q x (a + 1) hp hqp h hqx hpx)) _

lemma D_dvd_pp (p x : ℕ) (hp : p.Prime) (hx : x ≠ 0) (hpx : p ^ p ∣ x) : p ^ p ∣ D x := by
  unfold D
  refine Finset.dvd_sum fun q hq => ?_
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqx : q ∣ x := Nat.dvd_of_mem_primeFactors hq
  by_cases h : q = p
  · rw [h]
    have hv : p ≤ x.factorization p := (Nat.Prime.pow_dvd_iff_le_factorization hp hx).1 hpx
    rcases Nat.eq_or_lt_of_le hv with heq | hlt
    · obtain ⟨t, ht⟩ : ∃ t, p = t + 1 := ⟨p - 1, by have := hp.pos; omega⟩
      have h1 : p ^ t ∣ x / p := term_self p x t hp (by rw [← ht]; exact hpx)
      have e : p ^ p = p ^ t * p := by rw [← pow_succ, ← ht]
      rw [← heq, e]
      exact Nat.mul_dvd_mul h1 (dvd_refl p)
    · have h1 : p ^ (p + 1) ∣ x := (Nat.Prime.pow_dvd_iff_le_factorization hp hx).2 hlt
      exact Dvd.dvd.mul_right (term_self p x p hp h1) _
  · exact Dvd.dvd.mul_right (term_other p q x p hp hqp h hqx hpx) _

end OMA.A377992

open OMA.S_oeis_a377992 OMA.A377992 in
theorem OMA.solution : type_of% @OMA.S_oeis_a377992.main := by
  refine ⟨part1, ?_, ?_⟩
  · intro n hn x hx p hp hdvd
    have hpos : 0 < A024451 n := A_pos n (by omega)
    have hx0 : x ≠ 0 := by
      rintro rfl
      have h0 : D 0 = 0 := by simp [D]
      omega
    have h1 := D_dvd_pp p x hp hx0 hdvd
    rw [hx] at h1
    exact part1 n (by omega) p hp h1
  · intro hsq n hn x hx p hp hdvd
    have h1 := D_dvd p x 2 hp hdvd
    rw [hx] at h1
    have h2 := hsq n (by omega)
    rw [Nat.squarefree_iff_prime_squarefree] at h2
    exact h2 p hp (by rwa [← sq])
