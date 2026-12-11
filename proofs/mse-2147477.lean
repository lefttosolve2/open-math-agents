import OMAStatements.S_mse_2147477
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2147477.main := by
  rintro ⟨y, ⟨hy0, hy2⟩, hmin⟩
  have hy' : (0 : ℚ) < 2 * y := by positivity
  have hx0 : 0 < (y ^ 2 + 2) / (2 * y) := by positivity
  have hx2 : 2 < ((y ^ 2 + 2) / (2 * y)) ^ 2 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr hy2) (sub_pos.mpr hy2)]
  have hxy : (y ^ 2 + 2) / (2 * y) < y := by
    rw [div_lt_iff₀ hy']
    nlinarith
  linarith [hmin _ hx0 hx2]
