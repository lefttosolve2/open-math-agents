import OMAStatements.S_mo_251895
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251895.main := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun h 0
    norm_num at h1
  · intro x
    simp
  · intro v
    simp
