import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn q _ hq
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have hval := congrArg (fun m : ℕ => m.factorization q) hsum
  change (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)).factorization q =
    (2 * n).factorization q at hval
  rw [Nat.factorization_prod (fun r _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq, zero_add] at hval
  simpa only [Nat.add_comm 1] using hval.symm
