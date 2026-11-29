import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1.H2 := by
  intro k
  refine ((Set.finite_Iic k).biUnion fun j _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors j).subset ?_
  intro n hn
  exact Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hn.2) ⟨hn.1, rfl⟩
