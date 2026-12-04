import OMAStatements.S_mse_1309067
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1309067.main := by
  intro a b ha hb
  have hs := Real.sq_sqrt ha
  have ht := Real.sq_sqrt hb
  have s0 := Real.sqrt_nonneg a
  have t0 := Real.sqrt_nonneg b
  set s := √a
  set t := √b
  rw [← hs, ← ht]
  nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (t - 1 / 2)), mul_nonneg (sq_nonneg t) (sq_nonneg (s - 1 / 2)),
    sq_nonneg (s ^ 2 - t ^ 2)]
