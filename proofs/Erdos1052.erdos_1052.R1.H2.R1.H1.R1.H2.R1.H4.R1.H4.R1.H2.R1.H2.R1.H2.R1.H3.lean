import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro x B d hx hB hd
  calc x = ∏ q ∈ x.primeFactors, q ^ x.factorization q :=
        (Nat.factorization_prod_pow_eq_self hx).symm
    _ ≤ ∏ q ∈ x.primeFactors, (q + 1) ^ d q := by
        apply Finset.prod_le_prod' (fun q hq => ?_)
        exact (Nat.pow_le_pow_left (Nat.le_succ q) _).trans
          (Nat.pow_le_pow_right (Nat.succ_pos q) (hd q hq))
    _ ≤ ∏ q ∈ Finset.range (B + 1), (q + 1) ^ d q := by
        apply Finset.prod_le_prod_of_subset_of_one_le'
        · intro q hq
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hB q hq))
        · intro q _ _
          exact Nat.one_le_pow _ _ (Nat.succ_pos q)
