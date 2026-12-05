import OMAStatements.S_arxiv_2610_22550

namespace OMA.P_arxiv_2610_22550

open OMA.S_arxiv_2610_22550

theorem solution : type_of% @OMA.S_arxiv_2610_22550.main := by
  intro ι _ w x t hw
  have hmean : mean w (fun i => mean w x + t * (x i - mean w x)) = mean w x := by
    set m := mean w x
    change ∑ i, w i * (m + t * (x i - m)) = m
    have hsplit : ∀ i, w i * (m + t * (x i - m)) = m * w i + t * (w i * x i) - (t * m) * w i := by
      intro i; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change m * (∑ i, w i) + t * m - t * m * (∑ i, w i) = m
    rw [hw]
    ring
  unfold variance
  rw [hmean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring


end OMA.P_arxiv_2610_22550

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22550.main :=
  OMA.P_arxiv_2610_22550.solution
