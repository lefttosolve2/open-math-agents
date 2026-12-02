import OMAStatements.S_mse_4227751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4227751.main := by
  intro α A B
  simp only [Set.ext_iff, Set.mem_diff]
  constructor <;> intro h x <;> have hx := h x <;> tauto
