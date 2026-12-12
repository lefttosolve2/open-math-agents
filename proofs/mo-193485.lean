-- Upstream: statements/mo-193485.lean (declaration OMA.S_mo_193485.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_193485
import Mathlib

open OMA.S_mo_193485

theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  refine ⟨fun c r hr h => ?_, fun r hr => ⟨0, 1, by simp [hr], by simp [hr]⟩⟩
  obtain ⟨h0, h1⟩ := h
  rw [abs_lt] at h0 h1
  linarith
