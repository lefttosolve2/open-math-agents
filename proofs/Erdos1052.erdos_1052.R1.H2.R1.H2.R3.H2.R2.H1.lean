import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2
import Mathlib

/-! Proof of the exact two-adic balance, simple exponent at `3`, and Mersenne exclusion. -/

namespace ProofR1H2R1H2R3H2R2H1
open OMA.R_Erdos1052_erdos_1052_R1


lemma two_dvd_of_isUnitaryPerfect_local {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  by_contra h0
  have hv0 : padicValNat 2 n = 0 := by omega
  have hpos : 0 < n := hn.2
  have hnot2 : ¬ 2 ∣ n := by
    intro hd
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hge : 1 ≤ padicValNat 2 n := (padicValNat_dvd_iff_le hpos.ne').mp (by simpa using hd)
    omega
  have hnotmem : 2 ∉ n.primeFactors := fun hm => hnot2 (Nat.dvd_of_mem_primeFactors hm)
  have hfilt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hp h2
    exact hnotmem (h2 ▸ hp)
  have hcard : n.primeFactors.card ≤ 1 := by
    have := card_odd_primeFactors_le hn
    rw [hfilt, hv0] at this
    exact this
  have hbal := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hpos.ne'
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
  rcases hcases with hc0 | hc1
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc0
    rw [hemp, Finset.prod_empty] at hbal hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    rw [hp, Finset.prod_singleton] at hbal hself
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp]; simp)
    have h1 : n = 1 := by omega
    rw [h1] at hp
    simp at hp

lemma two_factorization_one_add_two_pow {e : ℕ} (he : 1 ≤ e) :
    (1 + 2 ^ e).factorization 2 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hdvd
  have hpow : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
  have h1 : 2 ∣ (1 + 2 ^ e) - 2 ^ e := Nat.dvd_sub hdvd hpow
  simp at h1

theorem h1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2.H1 := by
  intro n hn h4a
  have hnpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hnpos.ne'
  have ha1 : 1 ≤ padicValNat 2 n :=
    two_dvd_of_isUnitaryPerfect_local hn
  have ha4 : 4 ≤ padicValNat 2 n := by omega
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have h2n_val : (2 * n).factorization 2 = 1 + padicValNat 2 n := by
    rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_def n Nat.prime_two]
  have hlhs_val : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have hdrop2 : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
        (1 + p ^ n.factorization p).factorization 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≠ 2)]
    suffices h0 : ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≠ 2),
        (1 + p ^ n.factorization p).factorization 2 = 0 by omega
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp2 : p = 2 := by omega
    subst hp2
    have he1 : 1 ≤ n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two]
      exact ha1
    exact two_factorization_one_add_two_pow he1
  have heq_tot : 1 + padicValNat 2 n =
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
        (1 + p ^ n.factorization p).factorization 2 := by
    calc
      1 + padicValNat 2 n = (2 * n).factorization 2 := h2n_val.symm
      _ = (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by rw [hprod]
      _ = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := hlhs_val
      _ = _ := hdrop2
  have hset : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) := by
    ext p
    simp [Finset.mem_erase, and_comm]
  have hid : padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    rw [hset]
    omega
  refine ⟨hid, ?_⟩
  intro p hp
  have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
  have hodd : Odd p := by
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    exact hprime.odd_of_ne_two hp2
  have hpowodd : Odd (p ^ n.factorization p) := hodd.pow
  have hEven : Even (1 + p ^ n.factorization p) := hpowodd.one_add
  have hdvd : 2 ∣ 1 + p ^ n.factorization p := hEven.two_dvd
  have hposfactor : 1 + p ^ n.factorization p ≠ 0 := by positivity
  exact (Nat.prime_two.dvd_iff_one_le_factorization hposfactor).mp hdvd


end ProofR1H2R1H2R3H2R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2.H1 :=
  ProofR1H2R1H2R3H2R2H1.h1
