import OMAStatements.S_mo_456404
import Mathlib

/- Unfold the pairing and the reflection; everything is a ring identity. -/
theorem OMA.solution : type_of% @OMA.S_mo_456404.main := by
  intro k x y
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.S_mo_456404.pairing, OMA.S_mo_456404.reflect]
    ring
  · simp [OMA.S_mo_456404.reflect]
  · intro v
    refine ⟨?_, ?_, ?_⟩
    · simp [OMA.S_mo_456404.pairing, v]
    · simp [OMA.S_mo_456404.pairing, OMA.S_mo_456404.reflect, v]
    · simp [OMA.S_mo_456404.pairing, OMA.S_mo_456404.reflect, v]
