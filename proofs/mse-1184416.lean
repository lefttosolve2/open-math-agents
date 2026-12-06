import OMAStatements.S_mse_1184416
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1184416.main := by
  intro a b ha hb
  obtain ⟨M, hM⟩ := hb
  have h1 : Filter.Tendsto (fun n => |a n| * M) Filter.atTop (nhds 0) := by
    have := (Filter.Tendsto.abs ha).mul_const M
    simpa using this
  refine squeeze_zero_norm (fun n => ?_) h1
  show ‖a n * b n‖ ≤ |a n| * M
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hM n) (abs_nonneg _)
