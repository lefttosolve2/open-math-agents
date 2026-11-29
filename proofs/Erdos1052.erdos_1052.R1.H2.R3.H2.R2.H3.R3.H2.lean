import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R3
-- Credit: @k-sandhu

open scoped BigOperators

lemma odd_pow_mod_two (a e : ℕ) (ha : a % 2 = 1) : (a ^ e) % 2 = 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp [pow_succ, Nat.mul_mod, ih, ha]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R3.H2 := by
  intro n hn hprod
  have hterm : ∀ p ∈ n.primeFactors.erase 2, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp_ne : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_mem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_odd : p % 2 = 1 := by
      rcases hp_prime.eq_two_or_odd with h2 | hodd
      · exact absurd h2 hp_ne
      · exact hodd
    have hpow : (p ^ n.factorization p) % 2 = 1 := odd_pow_mod_two p (n.factorization p) hp_odd
    omega
  have hdvd1 : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hterm
  have hdvd2 : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors)
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hprod]
    exact hdvd1.trans hdvd2
  have hmul : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have hsodd : ¬ 2 ∣ n / 2 ^ n.factorization 2 :=
    Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
  by_contra hlt
  have hle : n.factorization 2 + 2 ≤ (n.primeFactors.erase 2).card := by omega
  have hdvd3 : 2 ^ (n.factorization 2 + 2) ∣ 2 * n :=
    (pow_dvd_pow 2 hle).trans hdvd
  have heq : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    calc
      2 * n = 2 * (2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2)) := by rw [hmul]
      _ = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by ring
  rw [heq] at hdvd3
  have hdvd4 : 2 ^ (n.factorization 2 + 1) * 2 ∣
      2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    simpa [pow_succ] using hdvd3
  rcases hdvd4 with ⟨k, hk⟩
  have hpos : (2 ^ (n.factorization 2 + 1) : ℕ) ≠ 0 := by positivity
  have h2dvd : 2 ∣ n / 2 ^ n.factorization 2 :=
    ⟨k, mul_left_cancel₀ hpos (by rw [hk, mul_assoc])⟩
  exact hsodd h2dvd
