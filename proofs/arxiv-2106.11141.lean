import OMAStatements.S_arxiv_2106_11141

-- Problem: $\ell$-adic images of Galois for elliptic curves over $\mathbb{Q}$
-- Upstream: formal-conjectures statements/arxiv-2106.11141.lean:0 (declaration OMA.S_arxiv_2106_11141.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11141.main := by
  intros; first | decide +kernel | (interval_cases n <;> decide +kernel) | (interval_cases k <;> decide +kernel) | (interval_cases N <;> decide +kernel)
