import OMAStatements.S_mo_402958
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402958.main := by

  intro d a w ha
  have hS : 0 ≤ ∑ j, (w j)^2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  exact ⟨one_div_pos.mpr (by linarith), one_div_le_one_div_of_le ha (by linarith)⟩
