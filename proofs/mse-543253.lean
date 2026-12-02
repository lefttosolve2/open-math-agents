import OMAStatements.S_mse_543253
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_543253.main := by
  intro x y hx hy
  have hxy : 0 ≤ x * y := by positivity
  have hs := Real.sq_sqrt hxy
  have h0 := Real.sqrt_nonneg (x * y)
  have hb : Real.sqrt (x * y) ≤ (x + y) / 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg (x - y)]
  refine ⟨?_, hb⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hb)]
