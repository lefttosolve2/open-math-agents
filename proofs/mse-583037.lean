import OMAStatements.S_mse_583037
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_583037.main := by
  intro a b c h
  by_contra hc
  push_neg at hc
  have hs : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by positivity
  have hp : 0 < a * b * c := by nlinarith
  have h3 : 3 * (a * b * c) ≤ a + b + c := by linarith
  have hq : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h9 : 9 * (a * b * c) ^ 2 ≤ (a + b + c) ^ 2 := by
    nlinarith [mul_le_mul h3 h3 (by positivity) (by linarith)]
  have hp1 : a * b * c < 1 := by nlinarith
  have amgm : 27 * (a ^ 2 * b ^ 2 * c ^ 2) ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 := by
    have hu := sq_nonneg a
    have hv := sq_nonneg b
    have hw := sq_nonneg c
    nlinarith [mul_nonneg hu (sq_nonneg (b ^ 2 - c ^ 2)), mul_nonneg hu (sq_nonneg (a ^ 2 - b ^ 2)),
      mul_nonneg hu (sq_nonneg (a ^ 2 - c ^ 2)), mul_nonneg hv (sq_nonneg (b ^ 2 - c ^ 2)),
      mul_nonneg hv (sq_nonneg (a ^ 2 - b ^ 2)), mul_nonneg hv (sq_nonneg (a ^ 2 - c ^ 2)),
      mul_nonneg hw (sq_nonneg (b ^ 2 - c ^ 2)), mul_nonneg hw (sq_nonneg (a ^ 2 - b ^ 2)),
      mul_nonneg hw (sq_nonneg (a ^ 2 - c ^ 2))]
  have h1 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 < (3 * (a * b * c)) ^ 3 := by
    gcongr <;> linarith
  have h2 : (a * b * c) ^ 3 < (a * b * c) ^ 2 := by
    nlinarith [mul_pos (pow_pos hp 2) (sub_pos.mpr hp1)]
  have e : a ^ 2 * b ^ 2 * c ^ 2 = (a * b * c) ^ 2 := by ring
  nlinarith [h1, h2, amgm, e]
