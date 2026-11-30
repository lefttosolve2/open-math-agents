import OMAStatements.S_arxiv_2611_25741

/-!
# arxiv-2611.25741, Theorem 3.11: modularity of rank on cut sets

`rank C = n - 1 - |C|`, so the identity is `|C| + |D| = |C ∩ D| + |C ∪ D|`
(`Finset.card_union_add_card_inter`).
-/

-- Problem: arXiv 2611.25741, Theorem 3.11 (rank modularity in the permutohedron face lattice)
-- Credit: @SulkBash

open OMA.S_arxiv_2611_25741

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25741.main := by
  intro n C D _ _ _ _
  have h := Finset.card_union_add_card_inter C D
  unfold rank
  have h' : ((C ∪ D).card : ℤ) + ((C ∩ D).card : ℤ) = (C.card : ℤ) + (D.card : ℤ) := by
    exact_mod_cast h
  linarith
