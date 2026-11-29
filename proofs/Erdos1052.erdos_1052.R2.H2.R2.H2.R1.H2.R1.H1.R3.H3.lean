import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R3
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H1.R3.H3

A unitary perfect number `n` is even, and `2 ^ a + 1` divides its odd part `n / 2 ^ a`, where
`a = n.factorization 2`.

The product formula `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` comes from the lemmas
`sum_udiv_of_isUnitaryPerfect` and `sum_udiv_eq_prod` of the merged reduction
`reductions/Erdos1052.erdos_1052.R2.lean` (ubuwaits, with lemmas from adammcarter), in scope through
this step's import chain.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R3.H3 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hform : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
    exact hsum
  -- Evenness: the argument below is copied from the merged proof
  -- proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H1.lean (DPS0340).
  have heven : 2 ∣ n := by
    by_contra hodd
    have hnot2 : 2 ∉ n.primeFactors := fun h => hodd (Nat.mem_primeFactors.mp h).2.1
    have h2pow : 2 ^ n.primeFactors.card ∣ 2 * n := by
      rw [← hform, ← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hpp := (Nat.mem_primeFactors.mp hp).1
      have hpne : p ≠ 2 := fun h => hnot2 (h ▸ hp)
      have hpodd : Odd p := hpp.odd_of_ne_two hpne
      exact even_iff_two_dvd.mp (by rw [add_comm]; exact hpodd.pow.add_one)
    have hcard_lt2 : n.primeFactors.card < 2 := by
      by_contra hge
      have h4 : 4 ∣ 2 * n := dvd_trans (show 2 ^ 2 ∣ 2 ^ n.primeFactors.card from
        Nat.pow_dvd_pow 2 (by omega)) h2pow
      obtain ⟨k, hk⟩ := h4
      exact hodd ⟨k, by omega⟩
    interval_cases hc : n.primeFactors.card
    · have he : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc
      rw [he, Finset.prod_empty] at hform
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
      have hne : n ≠ 0 := hpos.ne'
      have hprod_n : p ^ n.factorization p = n := by
        have := Nat.prod_primeFactors_pow_factorization hne
        rw [hp, Finset.prod_singleton] at this
        exact this.symm
      rw [hp, Finset.prod_singleton, hprod_n] at hform
      have hpmem : p ∈ n.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
      have hpp := (Nat.mem_primeFactors.mp hpmem).1
      have hndvd : p ∣ n := (Nat.mem_primeFactors.mp hpmem).2.1
      have hge2 : 2 ≤ n := le_trans hpp.two_le (Nat.le_of_dvd hpos hndvd)
      omega
  have ha1 : 1 ≤ n.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hpos.ne' heven
  refine ⟨ha1, ?_⟩
  -- Divisibility: the h3 block of the merged proof
  -- proofs/Erdos1052.erdos_1052.R3.H2.R3.H3.R1.H3.lean (DPS0340).
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hdvd2n : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← hform, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h2pow : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have h2mul : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2pow]
  rw [h2mul] at hdvd2n
  have hcop2 : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) := by
    apply Nat.Coprime.pow_right
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    rw [Nat.coprime_two_right, Nat.odd_iff]
    obtain ⟨k, hk⟩ := h2p
    omega
  exact hcop2.dvd_of_dvd_mul_left hdvd2n
