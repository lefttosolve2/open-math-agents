import OMAStatements.S_mse_1523096
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1523096.main := by
  intro a b ha hb
  apply Real.abs_le_sqrt
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have e : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by linear_combination (-1) * h1 + h2
  have hsum : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  have hle : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b := by
    rw [abs_le]
    constructor <;> nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  rw [e, abs_mul, abs_of_nonneg hsum]
  calc (Real.sqrt a - Real.sqrt b) ^ 2 = |Real.sqrt a - Real.sqrt b| * |Real.sqrt a - Real.sqrt b| := by
        rw [abs_mul_abs_self]; ring
    _ ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
