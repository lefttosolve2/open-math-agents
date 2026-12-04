import OMAStatements.S_arxiv_2610_22550
import Mathlib

open OMA.S_arxiv_2610_22550

private lemma mean_dilate {ι : Type*} [Fintype ι] (w x : ι → ℝ) (t : ℝ)
    (h : ∑ i, w i = 1) : mean w (fun i => mean w x + t * (x i - mean w x)) = mean w x := by
  calc
    _ = ∑ i, (w i * (mean w x - t * mean w x) + t * (w i * x i)) := by
      unfold mean
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h]
      unfold mean
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22550.main := by
  intro ι _ w x t h
  unfold variance
  rw [mean_dilate w x t h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  ring
