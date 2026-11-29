import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

open Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  refine ⟨hpos, ?_, hsum⟩
  by_contra hnot2
  by_cases hn1 : n = 1
  · subst hn1; simp at hsum
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩
    by_cases hcard : (n.primeFactors.erase p).Nonempty
    · obtain ⟨q, hq⟩ := hcard
      obtain ⟨hqp, hqmem⟩ := Finset.mem_erase.mp hq
      have hqp' : q.Prime := Nat.prime_of_mem_primeFactors hqmem
      have hp2 : p ≠ 2 := fun h => hnot2 (h ▸ hpn)
      have hq2 : q ≠ 2 := fun h => hnot2 (h ▸ Nat.dvd_of_mem_primeFactors hqmem)
      have h2p : 2 ∣ 1 + p ^ n.factorization p := by
        obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hp2).pow (n := n.factorization p); omega
      have h2q : 2 ∣ 1 + q ^ n.factorization q := by
        obtain ⟨k, hk⟩ := (hqp'.odd_of_ne_two hq2).pow (n := n.factorization q); omega
      have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hpmem
        · exact (Finset.mem_singleton.mp hx) ▸ hqmem
      have hd4 : 4 ∣ 2 * n := by
        rw [← hsum]
        have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
        rw [Finset.prod_pair hqp.symm] at hd
        exact (mul_dvd_mul h2p h2q).trans hd
      obtain ⟨c, hc⟩ := hd4
      exact hnot2 ⟨c, by omega⟩
    · have heq : n.primeFactors = {p} := by
        ext r
        constructor
        · intro hr
          rw [Finset.mem_singleton]
          by_contra hrp
          exact hcard ⟨r, Finset.mem_erase.mpr ⟨hrp, hr⟩⟩
        · intro hr
          exact (Finset.mem_singleton.mp hr) ▸ hpmem
      have hn_eq := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
      rw [heq, Finset.prod_singleton] at hsum hn_eq
      rw [hn_eq] at hsum
      have : n = 1 := by omega
      exact hn1 this
