import OMAStatements.S_mse_1169587
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1169587.main := by
  intro ε hε
  refine ⟨ε, hε, fun x y hx hy h => ?_⟩
  have hx1 : 0 < x + 1 := by linarith
  have hy1 : 0 < y + 1 := by linarith
  have e : x / (x + 1) - y / (y + 1) = (x - y) / ((x + 1) * (y + 1)) := by
    rw [div_sub_div _ _ hx1.ne' hy1.ne']
    ring
  rw [e, abs_div, abs_of_pos (mul_pos hx1 hy1), div_lt_iff₀ (mul_pos hx1 hy1)]
  nlinarith [abs_nonneg (x - y), mul_nonneg hε.le (mul_nonneg hx hy), mul_nonneg hε.le hx, mul_nonneg hε.le hy]
