import OMAStatements.S_arxiv_2206_11111

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_11111.main := by
  intro k _ n M _ _ _ N
  let R := OMA.S_arxiv_2206_11111.GroupRing k n
  have hle : Module.annihilator R M ≤ Module.annihilator R N := by
    intro r hr
    rw [Module.mem_annihilator] at hr ⊢
    intro x
    exact Subtype.ext (hr x.1)
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle)
