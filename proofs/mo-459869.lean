import OMAStatements.S_mo_459869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_459869.main := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro u v _ _ hpos
    rw [div_le_iff₀ hpos]
    constructor <;> intro h <;> linarith
  · rw [intervalIntegral.integral_div, integral_id]
    norm_num
