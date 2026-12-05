import OMAStatements.S_arxiv_2608_28484
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_28484.main := by
  intro ι R _ _ _ E _ w
  rw [Fintype.sum_sigma]
  change _ = ∑ σ : Equiv.Perm ι, ∏ i, (∑ e, w (σ i) i e)
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact (Fintype.prod_sum (fun j (e : E (σ j) j) => w (σ j) j e)).symm
