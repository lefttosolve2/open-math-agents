import OMAStatements.S_oeis_a383229

theorem OMA.solution : type_of% @OMA.S_oeis_a383229.main := fun k₁ k₂ h _ _ _ =>
  ⟨k₂ - k₁, 1, by omega, .inl ⟨0, by simp [GenContFract.contsAux]⟩, (mul_one _).symm⟩
