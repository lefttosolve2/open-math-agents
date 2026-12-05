import OMAStatements.S_arxiv_2207_09757

namespace OMA.P_arxiv_2207_09757

open OMA.S_arxiv_2207_09757

theorem disproof : ¬ (∀ N i : ℕ, 2 * N + 1 < i → ∀ j ≤ i,
    |L (N + 1 / 2) i j| ≤ |L (N + 1 / 2) i ((i - 1 + N) / 2)|) := by
  intro h
  have h1 := h 0 2 (by decide) 1 (by decide)
  norm_num [L, Finset.prod_range_one] at h1

end OMA.P_arxiv_2207_09757

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2207_09757.main) := OMA.P_arxiv_2207_09757.disproof
