import OMAStatements.S_mse_988546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_988546.main := by
  intro x hx0 hx1
  have e : 1 / (x + 1 / x) = x / (x ^ 2 + 1) := by
    have : x ≠ 0 := hx0.ne'
    first | (field_simp; ring) | field_simp
  rw [e]
  have h1 : x / (x ^ 2 + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x - 1)]
  have h2 : (1:ℝ) / 2 ≤ Real.sqrt ((2 * x ^ 2 - 2 * x + 1) / 2) := by
    rw [Real.le_sqrt (by norm_num) (by nlinarith [sq_nonneg (x - 1 / 2)])]
    nlinarith [sq_nonneg (x - 1 / 2)]
  linarith
