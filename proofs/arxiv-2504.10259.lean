import OMAStatements.S_arxiv_2504_10259
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_10259.main := by
  intro p f s
  funext x
  simp only [OMA.S_arxiv_2504_10259.blur]
  have h := MeasureTheory.integral_sub_right_eq_self
    (μ := (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)))
    (fun u : ℝ × ℝ => f (x - u) * p u) s
  rw [← h]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have e : x - (y - s) = x - y + s := by abel
  simp only [e]
