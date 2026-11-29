import OMAStatements.S_mo_421176
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_421176.main := by
  constructor
  · intro a b c
    ring
  · intro x y z h
    refine ⟨x, 0, -y, ?_, ?_, ?_⟩
    · ring
    · ring
    · rw [← h]
      ring
