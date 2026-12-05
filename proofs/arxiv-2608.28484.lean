import OMAStatements.S_arxiv_2608_28484

-- Problem: An Alexander Polynomial Refinement for Alternating Links, with Trapezoidal Properties
-- Upstream: formal-conjectures statements/arxiv-2608.28484.lean:0 (declaration OMA.S_arxiv_2608_28484.main)
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_28484.main := by
  intro ι R _ _ _ E _ w
  simp only [Matrix.permanent]
  rw [Fintype.sum_sigma]
  congr 1
  ext σ
  rw [← Fintype.piFinset_univ (β := fun j => E (σ j) j)]
  rw [← Finset.prod_univ_sum (fun j => Finset.univ) (fun j e => w (σ j) j e)]

