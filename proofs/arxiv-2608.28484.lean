import OMAStatements.S_arxiv_2608_28484

namespace OMA.P_arxiv_2608_28484

open OMA.S_arxiv_2608_28484

theorem solution : type_of% @OMA.S_arxiv_2608_28484.main := by
  intro ι R _ _ _ E _ w
  rw [Fintype.sum_sigma]
  unfold Matrix.permanent
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact (Fintype.prod_sum (fun j e => w (σ j) j e)).symm


end OMA.P_arxiv_2608_28484

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_28484.main :=
  OMA.P_arxiv_2608_28484.solution
