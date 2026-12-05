import OMAStatements.S_mse_1047962
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1047962.main := by
  refine ⟨fun n => n - 1, fun n => n + 1, ?_, ?_⟩
  · funext n
    simp
  · intro h
    have := congrFun h 0
    simp at this
