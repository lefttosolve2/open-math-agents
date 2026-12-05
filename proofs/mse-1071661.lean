import OMAStatements.S_mse_1071661
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1071661.main := by
  intro a b c ha hb hc h1 h2
  rw [div_add_div _ _ (pow_ne_zero 2 ha) (pow_ne_zero 2 hc),
    div_eq_div_iff (pow_ne_zero 2 hb) (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hc))] at h2
  have h3 : 2 * a ^ 2 * c ^ 2 = b ^ 2 * (a ^ 2 + c ^ 2) := by linear_combination h2
  have hb2 : b = (a + c) / 2 := by linarith
  subst hb2
  have h4 : ((a + c) ^ 2 - 4 * (a * c)) * ((a + c) ^ 2 + 2 * (a * c)) = 0 := by
    linear_combination (-4 : ℝ) * h3
  rcases mul_eq_zero.mp h4 with h5 | h5
  · have h6 : (a - c) ^ 2 = 0 := by linear_combination h5
    have h7 : a - c = 0 := (pow_eq_zero_iff two_ne_zero).mp h6
    left
    constructor <;> linarith
  · right
    linear_combination (1 / 4 : ℝ) * h5
