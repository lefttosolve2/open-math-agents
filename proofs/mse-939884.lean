import OMAStatements.S_mse_939884
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_939884.main := by
  intro a b ha hb
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) ((ha.add hb).div_const 2)
  show |a n * b n| ≤ (a n ^ 2 + b n ^ 2) / 2
  rw [abs_mul]
  nlinarith [sq_nonneg (|a n| - |b n|), sq_abs (a n), sq_abs (b n), abs_nonneg (a n), abs_nonneg (b n)]
