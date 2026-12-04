import OMAStatements.S_mse_207036
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_207036.main := by
  have k : ∀ a : ℝ, 0 < a → (a ^ ((1 : ℝ) / 3)) ^ 3 = a ∧ 0 < a ^ ((1 : ℝ) / 3) := by
    intro a ha
    refine ⟨?_, Real.rpow_pos_of_pos ha _⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
  obtain ⟨hx3, hx0⟩ := k 7 (by norm_num)
  obtain ⟨hy3, hy0⟩ := k 60 (by norm_num)
  generalize (7 : ℝ) ^ ((1 : ℝ) / 3) = x at hx3 hx0 ⊢
  generalize (60 : ℝ) ^ ((1 : ℝ) / 3) = y at hy3 hy0 ⊢
  have hxb : x < 1.915 := by
    by_contra h
    push_neg at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg x), mul_nonneg (sub_nonneg.2 h) hx0.le]
  by_contra h
  push_neg at h
  have hd : 0 ≤ 2 + x - y := by linarith
  nlinarith [mul_nonneg hd (sq_nonneg (2 + x)), mul_nonneg hd (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + x) hy0.le),
    mul_nonneg hd (sq_nonneg y), mul_pos (sub_pos.2 hxb) hx0]
