import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R3.H2 := by
  intro n hn hprod
  have h2dvd : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    have : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ≠ 2) →
        2 ^ s.card ∣ ∏ p ∈ s, (1 + p ^ n.factorization p) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; simp
      | cons q t hqt ih =>
        intro hs
        rw [Finset.card_cons, pow_succ, Finset.prod_cons, mul_comm]
        have hq := hs q (Finset.mem_cons_self q t)
        have hodd : Odd (q ^ n.factorization q) := (hq.1.odd_of_ne_two hq.2).pow
        have h2q : 2 ∣ 1 + q ^ n.factorization q := by
          obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
        exact mul_dvd_mul h2q (ih (fun r hr => hs r (Finset.mem_cons_of_mem hr)))
    refine this (n.primeFactors.erase 2) (fun p hp => ?_)
    have hmem := Finset.mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hmem.2, hmem.1⟩
  have hprod_dvd : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset (n.primeFactors.erase 2) n.primeFactors
      (fun p => 1 + p ^ n.factorization p) (Finset.erase_subset 2 n.primeFactors)
  have h2n : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := h2dvd.trans hprod_dvd
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp h2n
  rw [Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hle
  omega
