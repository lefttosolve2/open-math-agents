import OMAStatements.S_arxiv_2608_24702

open OMA.S_arxiv_2608_24702

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_24702.main := by
  intro n k _ _ f _ x
  congr 1
  unfold hilbertSchmidtSq
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Fin n).symm _ _ ?_
  intro j
  rw [iteratedFDeriv_succ_apply_left]
  rfl
