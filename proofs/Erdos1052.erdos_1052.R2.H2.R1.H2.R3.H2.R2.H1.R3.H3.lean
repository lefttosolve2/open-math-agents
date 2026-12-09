import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H1_R3

/-! Each odd prime factor of n contributes at least one factor of 2 on the left of the unitary equation. -/

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H1_R3.H3 := by
  intro n hn hprod
  have h2n : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul two_ne_zero hn.ne', Finsupp.add_apply, Nat.prime_two.factorization_self, add_comm]
  rw [← h2n, ← hprod, Nat.factorization_prod_apply fun p _ => by positivity, card_eq_sum_ones]
  refine le_trans (sum_le_sum fun p hp => ?_) (sum_le_sum_of_subset (erase_subset 2 _))
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).1 (odd_one.add_odd
    ((Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).eq_two_or_odd'.resolve_left (ne_of_mem_erase hp)).pow).two_dvd
