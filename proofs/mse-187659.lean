import OMAStatements.S_mse_187659
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_187659.main := by
  intro a b c ha1 ha2 hb1 hb2 hc1 hc2
  have hA : 0 < a + 1 := by linarith
  have hB : 0 < b + 1 := by linarith
  have hC : 0 < c + 1 := by linarith
  have hS : 0 < a + b + c := by linarith
  constructor
  · have t1 : (a + b) / (a + b + c) ≤ (a + b) / (c + 1) := by
      rw [div_le_div_iff₀ hS hC]
      nlinarith
    have t2 : (b + c) / (a + b + c) ≤ (b + c) / (a + 1) := by
      rw [div_le_div_iff₀ hS hA]
      nlinarith
    have t3 : (c + a) / (a + b + c) ≤ (c + a) / (b + 1) := by
      rw [div_le_div_iff₀ hS hB]
      nlinarith
    have e : (a + b) / (a + b + c) + (b + c) / (a + b + c) + (c + a) / (a + b + c) = 2 := by
      rw [← add_div, ← add_div, div_eq_iff hS.ne']
      ring
    linarith
  · rw [div_add_div _ _ hC.ne' hA.ne', div_add_div _ _ (mul_pos hC hA).ne' hB.ne',
      div_le_iff₀ (mul_pos (mul_pos hC hA) hB)]
    have x1 : 0 < 1 - a := by linarith
    have y1 : 0 < 1 - b := by linarith
    have z1 : 0 < 1 - c := by linarith
    have a0 : 0 < a := by linarith
    have b0 : 0 < b := by linarith
    have c0 : 0 < c := by linarith
    nlinarith [mul_pos x1 a0, mul_pos y1 b0, mul_pos z1 c0,
      mul_nonneg x1.le (sq_nonneg (b - c)), mul_nonneg y1.le (sq_nonneg (c - a)),
      mul_nonneg z1.le (sq_nonneg (a - b)), mul_pos (mul_pos x1 y1) z1]
