import OMAStatements.S_mse_543648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_543648.main := by
  intro x h1 h2
  rw [abs_of_nonpos h2, abs_le]
  constructor
  · have h := Real.sin_le (neg_nonneg.mpr h2)
    rw [Real.sin_neg] at h
    linarith
  · have h : Real.sin (-x) ≥ 0 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    rw [Real.sin_neg] at h
    linarith
