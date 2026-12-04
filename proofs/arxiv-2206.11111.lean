import OMAStatements.S_arxiv_2206_11111

namespace OMA.P_arxiv_2206_11111

open OMA.S_arxiv_2206_11111

theorem solution : type_of% @OMA.S_arxiv_2206_11111.main := by
  intro k _ n M _ _ _ N
  have hle : Module.annihilator (GroupRing k n) M ≤ Module.annihilator (GroupRing k n) N := by
    intro r hr
    rw [Module.mem_annihilator] at hr ⊢
    intro x
    exact Subtype.ext (hr x.1)
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)

end OMA.P_arxiv_2206_11111

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_11111.main :=
  OMA.P_arxiv_2206_11111.solution
