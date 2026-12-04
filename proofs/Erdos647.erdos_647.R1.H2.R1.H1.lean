import OMAReductions.R_Erdos647_erdos_647_R1_H2_R1

open ArithmeticFunction.sigma Finset

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1_H2_R1.H1 := by
  intro L U T B hB witness
  let J (m : ℕ) := Icc (max L (m + T + 1)) (min U (m + σ 0 m - 3))
  suffices h : B ⊆ (range (U + 1)).biUnion J by
    simpa only [J, Nat.card_Icc] using (card_le_card h).trans card_biUnion_le
  intro n hn
  obtain ⟨m, hm, hT, hbad⟩ := witness n hn
  obtain ⟨lo, hi⟩ := mem_Icc.mp (hB hn)
  exact mem_biUnion.mpr ⟨m, mem_range.mpr (by omega),
    mem_Icc.mpr ⟨max_le lo (by omega), le_min hi (by omega)⟩⟩
