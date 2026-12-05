import OMAStatements.S_arxiv_2607_22196

namespace OMA.P_arxiv_2607_22196

open OMA.S_arxiv_2607_22196

theorem solution : type_of% @OMA.S_arxiv_2607_22196.main := by
  intro X F
  have hinfF : Infinite (Finset X) := Infinite.of_injective F F.injective
  have hinfX : Infinite X := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    let _ : Finite X := hnot
    exact not_finite (Finset X)
  let g : ℕ ↪ X := Infinite.natEmbedding X
  refine ⟨fun n => {g n}, fun n => Finset.singleton_nonempty _, ?_⟩
  intro m n hmn
  simp only [Function.onFun, Finset.disjoint_singleton]
  exact g.injective.ne hmn

end OMA.P_arxiv_2607_22196

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_22196.main :=
  OMA.P_arxiv_2607_22196.solution
