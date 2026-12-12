import OMAStatements.S_mse_990536
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_990536.main := by
  rintro a b ha ⟨M, hM⟩
  refine squeeze_zero_norm (a := fun n => ‖a n‖ * M) (fun n => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using hM n) (norm_nonneg _)
  · simpa using (tendsto_norm_zero.comp ha).mul_const M
