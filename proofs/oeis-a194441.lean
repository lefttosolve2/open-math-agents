import OMAStatements.S_oeis_a194441

theorem OMA.solution : type_of% @OMA.S_oeis_a194441.main := by
  intro k j hjneg hjle hnonneg
  exact ⟨Int.toNat (2 ^ k + j), rfl⟩
