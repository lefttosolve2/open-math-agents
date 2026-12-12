import OMAStatements.S_mse_3484263
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3484263.main := by
  constructor
  · intro x y z _ _ _ h
    nlinarith [sq_nonneg (x + y + z - 2)]
  · have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hle : Real.sqrt 2 ≤ 2 := by nlinarith
    refine ⟨1 + Real.sqrt 2 / 2, 1 - Real.sqrt 2 / 2, 0, by positivity, by linarith, le_refl 0, ?_, ?_⟩
    · linear_combination hs / 2
    · linear_combination hs / 4
