import OMAStatements.S_arxiv_2207_09757

open Finset OMA.S_arxiv_2207_09757

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2207_09757.main) := by
  intro h
  have hh := h 1 4 (by decide) 3 (by decide)
  norm_num [L,prod_range_succ,Nat.choose] at hh
