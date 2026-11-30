import OMAStatements.S_arxiv_2206_11111

open OMA.S_arxiv_2206_11111

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_11111.main := by
  intro k _ n M _ _ _ N
  have inclusion : Module.annihilator (GroupRing k n) M ≤
      Module.annihilator (GroupRing k n) N := by
    intro r hr
    apply Module.mem_annihilator.mpr
    intro x
    apply Subtype.ext
    exact Module.mem_annihilator.mp hr (x : M)
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor inclusion)
    (Ideal.Quotient.factor_surjective inclusion)
