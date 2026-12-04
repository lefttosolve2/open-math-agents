import OMAStatements.S_arxiv_2206_11111

-- The formal target is an inequality for the Krull dimensions of annihilator quotients.
-- The arXiv abstract concerns the Poisson boundary of random walks on groups.

open OMA.S_arxiv_2206_11111

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_11111.main := by
  intro k _ n M _ _ _ N
  have h : Module.annihilator (GroupRing k n) M ≤
      Module.annihilator (GroupRing k n) N := by
    intro r hr
    apply Module.mem_annihilator.mpr
    intro x
    apply Subtype.ext
    exact Module.mem_annihilator.mp hr (x : M)
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor h)
    (Ideal.Quotient.factor_surjective h)
