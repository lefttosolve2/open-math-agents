import OMAStatements.S_mo_251895
import Mathlib

-- Problem: Elliptic equation with Laplace-Beltrami boundary condition
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- The constant functions 0 and 1 are two different solutions.

theorem OMA.solution : type_of% @OMA.S_mo_251895.main := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · intro x
    simp
  · intro v
    simp
