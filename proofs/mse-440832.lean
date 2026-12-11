import OMAStatements.S_mse_440832
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_440832.main := by
  intro α β f h
  exact ⟨Function.surjInv h, Function.surjInv_eq h⟩
