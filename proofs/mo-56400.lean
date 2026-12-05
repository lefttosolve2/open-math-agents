import OMAStatements.S_mo_56400
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_56400.main := by
  intro C hC
  refine ⟨C + 1, by linarith, by simp, ?_⟩
  have hpos : 0 < C + 1 := by linarith
  have hsqrt : 0 < Real.sqrt (C + 1) := Real.sqrt_pos.mpr hpos
  have hlt : C / (C + 1) < 1 := by
    rw [div_lt_one hpos]
    linarith
  calc (C / (C + 1)) * Real.sqrt (C + 1)
      < 1 * Real.sqrt (C + 1) := mul_lt_mul_of_pos_right hlt hsqrt
    _ = Real.sqrt (C + 1) := one_mul _
