import OMAStatements.S_arxiv_2608_28484

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_28484.main := by
  intro ι R _ _ _ E _ w
  change _ = ∑ σ : Equiv.Perm ι, ∏ j, ∑ e, w (σ j) j e
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun σ _ => (Fintype.prod_sum fun j => w (σ j) j).symm
