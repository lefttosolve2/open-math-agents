import OMAStatements.S_mse_4455028
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4455028.main := by
  intro x y hx hy
  have h1 : Real.sqrt (x - 1) ≤ x / 2 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (x / 2 - 1)]⟩
  have h2 : Real.sqrt (y - 1) ≤ y / 2 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (y / 2 - 1)]⟩
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)]
