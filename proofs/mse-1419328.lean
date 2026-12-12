import OMAStatements.S_mse_1419328
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1419328.main := by
  intro A B C hA hB hC hs h
  have hc : Real.cos C = Real.sin A * Real.sin B - Real.cos A * Real.cos B := by
    rw [show C = Real.pi - (A + B) by linarith, Real.cos_pi_sub, Real.cos_add]
    ring
  have h1 := Real.sin_sq_add_cos_sq A
  have h2 := Real.sin_sq_add_cos_sq B
  have hid : Real.cos A ^ 2 + Real.cos B ^ 2 + Real.cos C ^ 2
      + 2 * Real.cos A * Real.cos B * Real.cos C = 1 := by
    rw [hc]
    linear_combination Real.sin B ^ 2 * h1 + (1 - Real.cos A ^ 2) * h2
  have hsum : (Real.cos A - Real.cos B) ^ 2 + (Real.cos B - Real.cos C) ^ 2
      + (Real.cos C - Real.cos A) ^ 2 = 0 := by
    linear_combination 2 * hid + 2 * h
  have e1 : (Real.cos A - Real.cos B) ^ 2 = 0 := by
    nlinarith [sq_nonneg (Real.cos A - Real.cos B), sq_nonneg (Real.cos B - Real.cos C),
      sq_nonneg (Real.cos C - Real.cos A)]
  have e2 : (Real.cos B - Real.cos C) ^ 2 = 0 := by
    nlinarith [sq_nonneg (Real.cos A - Real.cos B), sq_nonneg (Real.cos B - Real.cos C),
      sq_nonneg (Real.cos C - Real.cos A)]
  have hab : Real.cos A = Real.cos B := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp e1)
  have hbc : Real.cos B = Real.cos C := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp e2)
  constructor
  · exact Real.injOn_cos ⟨hA.le, by linarith⟩ ⟨hB.le, by linarith⟩ hab
  · exact Real.injOn_cos ⟨hB.le, by linarith⟩ ⟨hC.le, by linarith⟩ hbc
