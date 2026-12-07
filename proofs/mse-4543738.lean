import OMAStatements.S_mse_4543738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4543738.main := by
  intro X _ x ⟨C, hC⟩
  exact cauchySeq_of_summable_dist (summable_of_sum_range_le (fun n => dist_nonneg) hC)
