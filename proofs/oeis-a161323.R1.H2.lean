import OMAReductions.R_oeis_a161323_R1
import Mathlib

open ArithmeticFunction Finset
open scoped sigma

private lemma prod_mod_four_eq_one {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, f i % 4 = 1) : (∏ i ∈ s, f i) % 4 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, h a (Finset.mem_insert_self a s),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

private lemma sum_pow_odd_dvd (p k : ℕ) :
    p + 1 ∣ ∑ i ∈ Finset.range (2 * k + 2), p ^ i := by
  induction k with
  | zero =>
    simp [Finset.sum_range_succ, add_comm]
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    refine dvd_add ih ?_
    refine ⟨p ^ (2 * k + 2), ?_⟩
    ring

theorem OMA.solution : OMA.R_oeis_a161323_R1.H2 := by
  intro n hp h4
  have hn0 : 0 < n := hp.2
  have hsig : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn0).mp hp
  have hnot_all : ¬ ∀ p ∈ n.primeFactors, p ^ (n.factorization p) % 4 = 1 := by
    intro hall
    have hprod := prod_mod_four_eq_one n.factorization.support (fun p => p ^ (n.factorization p))
      (by simpa [Nat.support_factorization] using hall)
    have hfac : ∏ i ∈ n.factorization.support, i ^ n.factorization i = n :=
      Nat.prod_factorization_pow_eq_self hn0.ne'
    rw [hfac] at hprod
    omega
  push Not at hnot_all
  obtain ⟨p, hp_mem, hp_mod⟩ := hnot_all
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_odd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h2 | h2
    · exfalso
      have : 2 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h2) hp_dvd
      omega
    · exact h2
  have hp4 : p % 4 = 3 := by
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h1 | h3
    · exfalso
      apply hp_mod
      rw [Nat.pow_mod, h1, one_pow]; rfl
    · exact h3
  set e := n.factorization p
  have he_odd : Odd e := by
    rcases Nat.even_or_odd e with ⟨k, hk⟩ | hodd
    · exfalso
      apply hp_mod
      rw [hk, ← two_mul, pow_mul, Nat.pow_mod, Nat.pow_mod p 2, hp4]
      norm_num
    · exact hodd
  obtain ⟨k, hk⟩ := he_odd
  have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  have hcop : Nat.Coprime (p ^ e) (n / p ^ e) := by
    simpa [e] using (Nat.coprime_ordCompl hp_prime hn0.ne').pow_left e
  have hmul : σ 1 n = σ 1 (p ^ e) * σ 1 (n / p ^ e) := by
    have hsplit : p ^ e * (n / p ^ e) = n := Nat.mul_div_cancel' hpe_dvd
    conv_lhs => rw [← hsplit]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  have hsig_pe : σ 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
    rw [sigma_one_apply, Nat.divisors_prime_pow hp_prime, Finset.sum_map]
    simp
  have h4_dvd_pe : 4 ∣ σ 1 (p ^ e) := by
    rw [hsig_pe, hk, show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    exact dvd_trans (by omega : 4 ∣ p + 1) (sum_pow_odd_dvd p k)
  have h4_dvd_sig : 4 ∣ σ 1 n := by
    rw [hmul]
    exact dvd_mul_of_dvd_left h4_dvd_pe _
  rw [hsig] at h4_dvd_sig
  omega
