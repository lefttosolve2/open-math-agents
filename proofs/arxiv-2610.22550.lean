import OMAStatements.S_arxiv_2610_22550

open OMA.S_arxiv_2610_22550

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22550.main := by
  intro ι inst w x t hw
  classical
  have ht : (∑ i, w i * (t * x i)) = (∑ i, w i * x i) * t := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hm : mean w (fun i => mean w x + t * (x i - mean w x)) = mean w x := by
    unfold mean
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, hw, one_mul]
    rw [ht]
    ring
  unfold variance
  rw [hm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring