import OMAStatements.S_mo_202096
import Mathlib

open OMA.S_mo_202096

-- Problem: Smallest Singular Value of a Random Matrix with Dependent Entries
-- Upstream: formal-conjectures statements/mo-202096.lean:0 (declaration main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_202096.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨?_, fun i => by simp [matrix]⟩
    rw [Matrix.det_fin_three]
    simp only [matrix]
    revert s
    decide +kernel
  · unfold matrix
    decide +kernel
  · unfold matrix
    decide +kernel
  · decide +kernel

