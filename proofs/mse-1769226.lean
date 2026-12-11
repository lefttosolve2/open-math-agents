import OMAStatements.S_mse_1769226
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1769226.main := by
  intro x
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hs3 := Real.sqrt_nonneg 3
  have hs5 := Real.sqrt_nonneg 5
  have hsc := Real.sin_sq_add_cos_sq x
  have e : ((2 * Real.sqrt 3 + 4) * Real.sin x + 4 * Real.cos x) ^ 2
      + ((2 * Real.sqrt 3 + 4) * Real.cos x - 4 * Real.sin x) ^ 2
      = ((2 * Real.sqrt 3 + 4) ^ 2 + 16) * (Real.sin x ^ 2 + Real.cos x ^ 2) := by ring
  rw [hsc, mul_one] at e
  have hcs : ((2 * Real.sqrt 3 + 4) * Real.sin x + 4 * Real.cos x) ^ 2 ≤ (2 * Real.sqrt 3 + 4) ^ 2 + 16 := by
    nlinarith [sq_nonneg ((2 * Real.sqrt 3 + 4) * Real.cos x - 4 * Real.sin x)]
  have h7 : 4 * Real.sqrt 3 ≤ 7 := by nlinarith
  have hk : 1 + 2 * Real.sqrt 3 ≤ 2 * Real.sqrt 5 := by
    by_contra hlt
    push_neg at hlt
    have hm := mul_self_lt_mul_self (by positivity) hlt
    nlinarith
  have hb : (2 * Real.sqrt 3 + 4) ^ 2 + 16 ≤ (2 * (2 + Real.sqrt 5)) ^ 2 := by nlinarith
  have hP : 0 ≤ 2 * (2 + Real.sqrt 5) := by positivity
  constructor <;> nlinarith
