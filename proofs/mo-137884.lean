-- Upstream: statements/mo-137884.lean (declaration OMA.S_mo_137884.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_137884
import Mathlib

open OMA.S_mo_137884

theorem OMA.solution : type_of% @OMA.S_mo_137884.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro v hv
    simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(2,-1), by simp [weights], by decide +kernel⟩
    · exact ⟨(-1,2), by simp [weights], by decide +kernel⟩
    · exact ⟨(1,1), by simp [weights], by decide +kernel⟩
    · exact ⟨(-2,1), by simp [weights], by decide +kernel⟩
    · exact ⟨(1,-2), by simp [weights], by decide +kernel⟩
    · exact ⟨(-2,-2), by simp [weights], by decide +kernel⟩
  · simp [candidates]
  · simp [candidates]
