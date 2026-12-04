import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2.H3 := by
  intro P A
  let primes := (Finset.range (P + 1)).filter Nat.Prime
  refine ⟨∏ q ∈ primes, q ^ A q, ?_⟩
  intro E f h
  calc
    (∏ q ∈ E, q ^ f q) ≤ ∏ q ∈ E, q ^ A q := by
      apply Finset.prod_le_prod
      · intros
        exact Nat.zero_le _
      · intro q hq
        exact Nat.pow_le_pow_right (h q hq).1.pos (h q hq).2.2
    _ ≤ ∏ q ∈ primes, q ^ A q := by
      apply Finset.prod_le_prod_of_subset_of_one_le'
      · intro q hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h q hq).2.1),
          (h q hq).1⟩
      · intro q hq _
        exact Nat.one_le_pow _ _ (Finset.mem_filter.mp hq).2.pos
