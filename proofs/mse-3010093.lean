import OMAStatements.S_mse_3010093
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3010093.main := by
  intro x y hx hy
  obtain ⟨M, hM⟩ := hy
  refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_) (hx.mul_right M)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _)
