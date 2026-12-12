import OMAReductions.R_Erdos1203_erdos_1203_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1203_erdos_1203_R1_H2_R1.H1 := by
  intro I A b t h
  by_contra! hrows
  apply h.not_ge
  calc
    _ ≤ ∑ i ∈ I, ((A i).powersetCard t).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, b.choose t := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.card_powersetCard]
      exact Nat.choose_le_choose t (hrows i hi)
    _ = I.card * b.choose t := by simp
