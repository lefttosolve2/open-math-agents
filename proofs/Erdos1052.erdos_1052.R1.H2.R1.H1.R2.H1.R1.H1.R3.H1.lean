import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3.H1 := by
  intro n h
  have h2 := congrArg (fun m => m.factorization 2)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) h.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm] at h2
  rw [← h2, Finset.card_eq_sum_ones]
  refine (Finset.sum_le_sum fun p hp =>
    Nat.prime_two.factorization_pos_of_dvd (by positivity) ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
  obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two
    (Finset.ne_of_mem_erase hp)).pow (n := n.factorization p)
  exact ⟨k + 1, by omega⟩
