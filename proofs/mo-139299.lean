import OMAStatements.S_mo_139299
import Mathlib

open OMA.S_mo_139299

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨1 / Real.sqrt 2, ?_, fun x y h => ?_⟩
  · rw [div_pow, one_pow, hsq]
    norm_num
  · have hval : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) * (1 / Real.sqrt 2) +
        (1 / Real.sqrt 2) ^ 2 = 3 / 2 := by
      rw [← sq, div_pow, one_pow, hsq]
      norm_num
    rw [hval]
    nlinarith [sq_nonneg (x - y)]
