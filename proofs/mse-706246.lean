import OMAStatements.S_mse_706246
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_706246.main := by
  rintro a b ha ⟨M, hM⟩
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) (ha.mul_right M)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM n) (abs_nonneg _)
