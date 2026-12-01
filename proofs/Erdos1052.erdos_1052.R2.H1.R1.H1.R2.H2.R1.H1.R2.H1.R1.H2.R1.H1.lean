import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have ha : 1 ≤ n.factorization 2 := by
    by_contra h
    have h0 : n.factorization 2 < 5 := by omega
    have h2 : 2 ∣ n := by
      rcases small_two_exponent hn h0 with h6 | h6 | h6 <;> rw [h6] <;> norm_num
    exact h ((Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp h2)
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mpr ha, hpos.ne'⟩
  have hne : ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p) ≠ 0 := fun p _ => by positivity
  have hv : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      (2 * n).factorization 2 := by rw [hsum]
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self,
    ← Finset.add_sum_erase n.primeFactors
      (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem] at hv
  have h20 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    obtain ⟨k, hk⟩ := h2p
    obtain ⟨j, hj⟩ := hd
    omega
  simp only [h20, zero_add] at hv
  have hsum2 : (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      n.factorization 2 + 1 := by
    rw [hv]; ring
  refine ⟨ha, hsum2, ?_⟩
  rw [← hsum2, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
  have hodd : Odd p := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
  have heven : 2 ∣ 1 + p ^ n.factorization p := (odd_one.add_odd hodd.pow).two_dvd
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp heven
