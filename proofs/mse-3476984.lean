import OMAStatements.S_mse_3476984
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3476984.main := by
  constructor
  · exact ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rintro t ⟨x, y, hx0, hx1, hy0, hy1, rfl⟩
    rw [div_add_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith)), div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_nonneg hx0 hy0, mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hy1), mul_nonneg hx0 (sub_nonneg.2 hx1),
      mul_nonneg hy0 (sub_nonneg.2 hy1), mul_nonneg (sub_nonneg.2 hx1) hy0, mul_nonneg hx0 (sub_nonneg.2 hy1)]
