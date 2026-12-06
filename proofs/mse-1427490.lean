import OMAStatements.S_mse_1427490
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1427490.main := by
  intro a h
  have hc : CauchySeq a := cauchySeq_of_summable_dist (by simpa [Real.dist_eq] using h)
  exact cauchySeq_tendsto_of_complete hc
