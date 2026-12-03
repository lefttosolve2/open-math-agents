import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H4_R1

-- Subbarao–Warren's fixed-support finiteness is formalized by @adammcarter
-- in the R1 reduction. Take the image under the 2-adic valuation.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H4_R1.H1 := by
  let T : Set ℕ := ⋃ k ∈ Set.Iic 16, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}
  have hT : T.Finite := (Set.finite_Iic 16).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hT.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn hk S _ _ _ _ _ _ _ _ _ _ _ _ _ _
  apply hA
  exact ⟨n, Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, hk, hn, rfl⟩, rfl⟩
