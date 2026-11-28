import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R2.H2

Embed `(2 ^ a + 1).primeFactors` into `n.primeFactors.erase 2`, establish `9 ≤ 2 ^ a + 1`, and
show every active seed prime satisfies `p ^ 2 ∣ n`.

Credit: @DPS0340
-/

namespace ProofR2H1R1H1R3H2R2H2

private lemma prod_eq_2n {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  exact hsum

private lemma prod_pf_pow {n : ℕ} (hn0 : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.factorization_prod_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

private lemma odd_count_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤
      n.factorization 2 + 1 := by
  have hpos : 0 < n := hn.2
  have hsum := prod_eq_2n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let O := n.primeFactors.erase 2
  have hO_eq : O = S ∪ R := by
    ext p
    simp only [O, S, R, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint S R := Finset.disjoint_left.mpr fun p hpS hpR =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hcard : S.card + R.card = O.card := by
    rw [hO_eq, Finset.card_union_of_disjoint hdisj]
  have htwo_dvd_O : 2 ^ O.card ∣ ∏ p ∈ O, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hpO => by
      obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpO
      have hodd : Odd p := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
      exact (odd_one.add_odd hodd.pow).two_dvd
  have hO_dvd_all : (∏ p ∈ O, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hsum]
    exact Finset.prod_dvd_prod_of_subset O n.primeFactors _ (Finset.erase_subset 2 _)
  have hpow_dvd : 2 ^ O.card ∣ 2 * n := htwo_dvd_O.trans hO_dvd_all
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide))
    (mul_ne_zero (by decide) hpos.ne')).mpr hpow_dvd 2
  rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hle
  change S.card + R.card ≤ n.factorization 2 + 1
  omega

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2.H2 := by
  intro n hn ha3
  have hn0 : n ≠ 0 := hn.2.ne'
  set a := n.factorization 2
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hdvd : 2 ^ a + 1 ∣ 2 * n := by
    rw [← prod_eq_2n hn, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hsub : (2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2 := by
    intro q hq
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqdvd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h2p : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2p).mp hqdvd
      omega
    have hqn : q ∣ n := (hqpr.coprime_iff_not_dvd.mpr (by
      intro h; have := Nat.le_of_dvd (by decide) h; have := hqpr.two_le; omega)).dvd_of_dvd_mul_left
      (hqdvd.trans hdvd)
    exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqpr, hqn, hn0⟩⟩
  have h9 : 9 ≤ 2 ^ a + 1 := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha3
    norm_num at this
    omega
  refine ⟨hsub, h9, ?_⟩
  · intro p hp hpQ
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpz := Nat.dvd_of_mem_primeFactors hp
    have hbal_zQ : (2 ^ a + 1) * (∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)) = 2 * n := by
      rw [← prod_eq_2n hn, add_comm]
      exact Finset.mul_prod_erase n.primeFactors (fun q => 1 + q ^ n.factorization q) h2mem
    have hp2_2n : p ^ 2 ∣ 2 * n := by
      rw [← hbal_zQ, pow_two]
      exact mul_dvd_mul hpz hpQ
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp (hsub hp)).1
    have hcop : Nat.Coprime (p ^ 2) 2 := (hpr.coprime_iff_not_dvd.mpr (by
      intro h; have := Nat.le_of_dvd (by decide) h; have := hpr.two_le; omega)).pow_left 2
    exact hcop.dvd_of_dvd_mul_left hp2_2n

end ProofR2H1R1H1R3H2R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2.H2 :=
  ProofR2H1R1H1R3H2R2H2.h2
