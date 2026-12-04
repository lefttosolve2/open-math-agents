import OMAStatements.S_arxiv_2206_11111

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_11111.main := by
  intro k _ n M _ _ _ N
  have h := N.subtype.annihilator_le_of_injective N.subtype_injective
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)
