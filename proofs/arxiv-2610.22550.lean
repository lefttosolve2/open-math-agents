import OMAStatements.S_arxiv_2610_22550

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22550.main := by
  intro ι _ w x t hw
  have hm : OMA.S_arxiv_2610_22550.mean w (fun i => OMA.S_arxiv_2610_22550.mean w x + t * (x i - OMA.S_arxiv_2610_22550.mean w x)) =
      OMA.S_arxiv_2610_22550.mean w x := by
    unfold OMA.S_arxiv_2610_22550.mean
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, mul_sub, Finset.sum_sub_distrib]
    have : ∑ i, w i * (t * x i) = t * ∑ i, w i * x i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, w i * (t * ∑ j, w j * x j) = t * ∑ j, w j * x j := by
      rw [← Finset.sum_mul, hw, one_mul]
    rw [this]; ring
  unfold OMA.S_arxiv_2610_22550.variance
  rw [hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring
