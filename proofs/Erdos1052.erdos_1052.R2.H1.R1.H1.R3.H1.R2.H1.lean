import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2
import Mathlib

/-! Proof of the exact two-adic valuation balance and lower bound on the two-adic exponent. -/

namespace ProofR2H1R1H1R3H1R2H1

lemma two_factorization_one_add_two_pow {e : ℕ} (he : 1 ≤ e) :
    (1 + 2 ^ e).factorization 2 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hdvd
  have hpow : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
  have h1 : 2 ∣ (1 + 2 ^ e) - 2 ^ e := Nat.dvd_sub hdvd hpow
  simp at h1

theorem h1 : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2.H1 := by
  intro n hn hS4
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hnpos.ne'
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0] at hsum
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisjRS : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun p hpR hpS => ?_
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have h2dvd_each : ∀ p ∈ R ∪ S, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp' : p ∈ n.primeFactors.erase 2 := hodd_part ▸ hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp'
    have hodd : Odd p := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
    obtain ⟨k, hk⟩ := hodd.pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have hpow2_dvd : 2 ^ (R.card + S.card) ∣ ∏ p ∈ R ∪ S, (1 + p ^ n.factorization p) := by
    rw [← Finset.card_union_of_disjoint hdisjRS]
    have h1 : ∏ _p ∈ R ∪ S, (2 : ℕ) ∣ ∏ p ∈ R ∪ S, (1 + p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_dvd _ _ h2dvd_each
    simpa [Finset.prod_const] using h1
  have hsub_pf : R ∪ S ⊆ n.primeFactors := by
    rw [← hodd_part]; exact Finset.erase_subset 2 _
  have hpow2_2n : 2 ^ (R.card + S.card) ∣ 2 * n := by
    rw [← hsum]
    exact hpow2_dvd.trans (Finset.prod_dvd_prod_of_subset (R ∪ S) n.primeFactors _ hsub_pf)
  have hcnt : S.card + R.card ≤ n.factorization 2 + 1 := by
    have hv := (Nat.factorization_le_iff_dvd (by positivity : 2 ^ (R.card + S.card) ≠ 0)
      (by positivity : 2 * n ≠ 0)).mpr hpow2_2n 2
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hv
    omega
  have ha3 : 3 ≤ n.factorization 2 := by omega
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
    have he1 : 1 ≤ n.factorization 2 := by omega
    exact two_factorization_one_add_two_pow he1
  have heq_tot : 1 + padicValNat 2 n =
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
        (1 + p ^ n.factorization p).factorization 2 := by
    calc
      1 + padicValNat 2 n = (2 * n).factorization 2 := h2n_val.symm
      _ = (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by rw [hsum]
      _ = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := hlhs_val
      _ = _ := hdrop2
  have hset : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) := by
    ext p
    simp [Finset.mem_erase, and_comm]
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hid : n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    rw [hset]
    omega
  refine ⟨ha3, hid, ?_⟩
  intro p hp
  have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hoddp : Odd p := hpprime.odd_of_ne_two hp2
  have heven : Even (1 + p ^ n.factorization p) := hoddp.pow.one_add
  have hnonzero : 1 + p ^ n.factorization p ≠ 0 := by positivity
  exact (Nat.prime_two.dvd_iff_one_le_factorization hnonzero).mp heven.two_dvd

end ProofR2H1R1H1R3H1R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2.H1 :=
  ProofR2H1R1H1R3H1R2H1.h1
