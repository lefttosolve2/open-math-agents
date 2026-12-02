import OMAStatements.S_mo_217754

theorem OMA.solution : type_of% @OMA.S_mo_217754.main := by
  intro n F
  calc F.card ≤ F.shatterer.card := Finset.card_le_card_shatterer F
    _ ≤ ∑ k ∈ Finset.Iic F.vcDim, (Fintype.card (Fin n)).choose k :=
        Finset.card_shatterer_le_sum_vcDim
    _ = ∑ k ∈ Finset.Iic F.vcDim, n.choose k := by simp
