import OMAReductions.R_oeis_a379724_R1_H1_R1
import Mathlib

-- Step oeis-a379724.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a379724.R1.H1.R1
-- Credit: @58trgrgy2s-oss
-- Almost perfect numbers with at most two distinct prime factors are powers of 2: for k = 2^a q^f,
-- (2^(a+1) - q)(q^f - 1) = 0 forces q even; for k = p^e q^f odd, the abundancy bound σ(k)/k < 15/8 fails.

namespace OMA.P_oeis_a379724_R1_H1_R1_H1

open OMA.S_oeis_a379724

lemma sig_eq (n : ℕ) : sigma n = ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]; rfl

lemma sig_mul {m n : ℕ} (h : m.Coprime n) : sigma (m * n) = sigma m * sigma n := by
  simp only [sig_eq]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

lemma sig_pp (p e : ℕ) (hp : p.Prime) :
    ((p : ℤ) - 1) * (sigma (p ^ e) : ℤ) = (p : ℤ) * (p : ℤ) ^ e - 1 := by
  unfold sigma
  rw [Nat.sum_divisors_prime_pow hp]
  push_cast
  rw [mul_comm, geom_sum_mul]; ring

lemma sig_pp_pos (p e : ℕ) (hp : p.Prime) : (p : ℤ) ^ e ≤ (sigma (p ^ e) : ℤ) := by
  unfold sigma
  have : p ^ e ≤ ∑ d ∈ (p ^ e).divisors, d :=
    Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ (pow_ne_zero _ hp.ne_zero))
  exact_mod_cast this

/-- k = 2^a * q^f, q odd prime, f ≥ 1: impossible. Also covers a = 0 (k = q^f). -/
lemma no_two_odd (a f q : ℕ) (hq : q.Prime) (hqo : q ≠ 2) (hf : 1 ≤ f)
    (h : sigma (2 ^ a * q ^ f) = 2 * (2 ^ a * q ^ f) - 1) : False := by
  have hcop : (2 ^ a).Coprime (q ^ f) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hqo))
  rw [sig_mul hcop] at h
  have h2 := sig_pp 2 a Nat.prime_two
  have hq' := sig_pp q f hq
  have hpos : 1 ≤ 2 * (2 ^ a * q ^ f) := by
    have := Nat.one_le_two_pow (n := a)
    have := Nat.one_le_pow f q hq.pos
    nlinarith
  have hz : ((sigma (2 ^ a) : ℤ)) * (sigma (q ^ f) : ℤ) = 2 * (2 ^ a * (q:ℤ) ^ f) - 1 := by
    have : ((sigma (2 ^ a) * sigma (q ^ f) : ℕ) : ℤ) = ((2 * (2 ^ a * q ^ f) - 1 : ℕ) : ℤ) := by
      rw [h]
    push_cast [Nat.cast_sub hpos] at this
    exact this
  have h2' : (sigma (2 ^ a) : ℤ) = 2 * 2 ^ a - 1 := by
    have : ((2:ℕ):ℤ) - 1 = 1 := by norm_num
    rw [this, one_mul] at h2; rw [h2]; push_cast; ring
  rw [h2'] at hz
  have key : (2 * 2 ^ a - (q:ℤ)) * ((q:ℤ) ^ f - 1) = 0 := by
    linear_combination ((q:ℤ) - 1) * hz - (2 * 2 ^ a - 1) * hq'
  rcases mul_eq_zero.mp key with h0 | h0
  · -- X = q, parity
    have : (q : ℤ) = 2 * 2 ^ a := by linarith
    have hev : 2 ∣ q := by
      have : (2:ℤ) ∣ (q:ℤ) := ⟨2 ^ a, this⟩
      exact_mod_cast this
    exact hqo ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hev).symm
  · have : (q:ℤ) ^ f = 1 := by linarith
    have : q ^ f = 1 := by exact_mod_cast this
    rcases Nat.pow_eq_one.mp this with h1 | h1
    · exact hq.one_lt.ne' h1
    · omega

/-- k = p^e * q^f, p q distinct odd primes: impossible. -/
lemma no_odd_odd (e f p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hpo : p ≠ 2)
    (he : 1 ≤ e) (hf : 1 ≤ f)
    (h : sigma (p ^ e * q ^ f) = 2 * (p ^ e * q ^ f) - 1) : False := by
  have hcop : (p ^ e).Coprime (q ^ f) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).mpr hpq.ne)
  rw [sig_mul hcop] at h
  have hp' := sig_pp p e hp
  have hq' := sig_pp q f hq
  have p3 : 3 ≤ p := by have := hp.two_le; omega
  have q5 : 5 ≤ q := by
    have : q ≠ 4 := by rintro rfl; norm_num at hq
    omega
  have hpos : 1 ≤ 2 * (p ^ e * q ^ f) := by
    have := Nat.one_le_pow e p hp.pos
    have := Nat.one_le_pow f q hq.pos
    nlinarith
  have hz : ((sigma (p ^ e) : ℤ)) * (sigma (q ^ f) : ℤ) = 2 * ((p:ℤ) ^ e * (q:ℤ) ^ f) - 1 := by
    have : ((sigma (p ^ e) * sigma (q ^ f) : ℕ) : ℤ) = ((2 * (p ^ e * q ^ f) - 1 : ℕ) : ℤ) := by
      rw [h]
    push_cast [Nat.cast_sub hpos] at this
    exact this
  have hPp : (p:ℤ) ≤ (p:ℤ) ^ e := by
    have : p ≤ p ^ e := Nat.le_self_pow (by omega) p
    exact_mod_cast this
  have hQq : (q:ℤ) ≤ (q:ℤ) ^ f := by
    have : q ≤ q ^ f := Nat.le_self_pow (by omega) q
    exact_mod_cast this
  set A : ℤ := (sigma (p ^ e) : ℤ)
  set B : ℤ := (sigma (q ^ f) : ℤ)
  set P : ℤ := (p:ℤ) ^ e
  set Q : ℤ := (q:ℤ) ^ f
  have p3' : (3:ℤ) ≤ p := by exact_mod_cast p3
  have q5' : (5:ℤ) ≤ q := by exact_mod_cast q5
  have hPQ : (p:ℤ) * q ≤ P * Q := by nlinarith
  have expand : ((p:ℤ) - 1) * ((q:ℤ) - 1) * (2 * (P * Q) - 1) = (p * P - 1) * (q * Q - 1) := by
    rw [← hz, ← hp', ← hq']; ring
  have hc : (1:ℤ) ≤ 2 * ((p:ℤ) - 1) * ((q:ℤ) - 1) - p * q := by nlinarith
  have step : (P * Q) * (2 * ((p:ℤ) - 1) * ((q:ℤ) - 1) - p * q) ≤ ((p:ℤ) - 1) * ((q:ℤ) - 1) - 1 := by
    nlinarith
  have : P * Q ≤ (P * Q) * (2 * ((p:ℤ) - 1) * ((q:ℤ) - 1) - p * q) := by
    have : (0:ℤ) ≤ P * Q := by nlinarith
    nlinarith
  nlinarith

lemma two_primes (e f p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (he : 1 ≤ e) (hf : 1 ≤ f)
    (h : sigma (p ^ e * q ^ f) = 2 * (p ^ e * q ^ f) - 1) : False := by
  by_cases hp2 : p = 2
  · subst hp2
    exact no_two_odd e f q hq (by omega) hf h
  · exact no_odd_odd e f p q hp hq hpq hp2 he hf h

lemma fact_pos {k p : ℕ} (h : p ∈ k.primeFactors) : 1 ≤ k.factorization p := by
  have := (Nat.mem_primeFactors.mp h)
  exact Nat.Prime.factorization_pos_of_dvd this.1 this.2.2 this.2.1

theorem main : OMA.R_oeis_a379724_R1_H1_R1.H1 := by
  intro k hk hcard h
  have hk0 : k ≠ 0 := by omega
  have hprod : (∏ p ∈ k.primeFactors, p ^ k.factorization p) = k :=
    Nat.prod_factorization_pow_eq_self hk0
  interval_cases hc : k.primeFactors.card
  · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at hc
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    have hpm : p ∈ k.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
    have hpp := (Nat.mem_primeFactors.mp hpm).1
    rw [hp, Finset.prod_singleton] at hprod
    by_cases hp2 : p = 2
    · exact ⟨k.factorization p, by rw [← hp2, hprod]⟩
    · exfalso
      rw [← hprod] at h
      apply no_two_odd 0 (k.factorization p) p hpp hp2 (fact_pos hpm)
      simpa using h
  · obtain ⟨p, q, hpq, hpq'⟩ := Finset.card_eq_two.mp hc
    have hpm : p ∈ k.primeFactors := by rw [hpq']; simp
    have hqm : q ∈ k.primeFactors := by rw [hpq']; simp
    have hpp := (Nat.mem_primeFactors.mp hpm).1
    have hqp := (Nat.mem_primeFactors.mp hqm).1
    rw [hpq', Finset.prod_pair hpq] at hprod
    exfalso
    rw [← hprod] at h
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · exact two_primes _ _ p q hpp hqp hlt (fact_pos hpm) (fact_pos hqm) h
    · rw [mul_comm (p ^ _)] at h
      exact two_primes _ _ q p hqp hpp hlt (fact_pos hqm) (fact_pos hpm) h

end OMA.P_oeis_a379724_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a379724_R1_H1_R1.H1 := OMA.P_oeis_a379724_R1_H1_R1_H1.main

