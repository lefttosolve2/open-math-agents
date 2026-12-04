import OMAStatements.S_mse_1596327
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1596327.main := by
  intro x y hx hy
  have ha : (0 : ℝ) < y - 1 := by linarith
  have hb : (0 : ℝ) < x - 1 := by linarith
  constructor
  · intro h
    rw [div_add_div _ _ ha.ne' hb.ne', div_eq_iff (mul_pos ha hb).ne'] at h
    have key : (x - 1) * (x - 2 * y + 2) ^ 2 + (y - 1) * (y - 2 * x + 2) ^ 2 = 0 := by linear_combination h
    have n1 := mul_nonneg hb.le (sq_nonneg (x - 2 * y + 2))
    have n2 := mul_nonneg ha.le (sq_nonneg (y - 2 * x + 2))
    have h1 : (x - 1) * (x - 2 * y + 2) ^ 2 = 0 := by linarith
    have h2 : (y - 1) * (y - 2 * x + 2) ^ 2 = 0 := by linarith
    have e1 : x - 2 * y + 2 = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · linarith
      · exact (pow_eq_zero_iff two_ne_zero).mp h
    have e2 : y - 2 * x + 2 = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · linarith
      · exact (pow_eq_zero_iff two_ne_zero).mp h
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num
