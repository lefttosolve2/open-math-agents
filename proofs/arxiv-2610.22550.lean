import OMAStatements.S_arxiv_2610_22550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22550.main := by
  intro ι _ w x t hw
  set μ := OMA.S_arxiv_2610_22550.mean w x with hμ
  have h1 : ∑ i, w i * (μ + t * (x i - μ)) =
      μ * ∑ i, w i + t * (∑ i, w i * x i) - t * μ * ∑ i, w i := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hm : OMA.S_arxiv_2610_22550.mean w (fun i => μ + t * (x i - μ)) = μ := by
    unfold OMA.S_arxiv_2610_22550.mean
    rw [h1, hw]
    have : ∑ i, w i * x i = μ := rfl
    rw [this]
    ring
  unfold OMA.S_arxiv_2610_22550.variance
  rw [hm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
