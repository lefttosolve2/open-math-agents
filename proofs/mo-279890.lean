import OMAStatements.S_mo_279890
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279890.main := by
  refine ⟨fun k n => ?_, fun k x n hx => ?_, fun k => ?_⟩
  · rw [Nat.pred_iterate]; omega
  · rw [Nat.pred_iterate]; omega
  · exact Nat.card_Iic k
