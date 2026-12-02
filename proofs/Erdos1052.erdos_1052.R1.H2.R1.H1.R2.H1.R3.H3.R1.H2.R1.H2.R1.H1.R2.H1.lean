import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1_H1_R2.H1 := by
  classical
  intro n p hn hp hp2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  simp_rw [Nat.add_comm 1] at hbal
  have h2 : ¬ p ∣ 2 := fun h => hp2
    (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
  have hsum : (∑ q ∈ n.primeFactors, (q ^ n.factorization q + 1).factorization p) =
      n.factorization p := by
    rw [← Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero (q ^ n.factorization q)),
      hbal, Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h2, zero_add]
  rw [← hsum]
  calc
    _ = ∑ q ∈ n.primeFactors, (if p ∣ q ^ n.factorization q + 1 then 1 else 0 : ℕ) := by simp
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro q _
        split_ifs with h
        · exact hp.factorization_pos_of_dvd (Nat.succ_ne_zero _) h
        · exact Nat.zero_le _
