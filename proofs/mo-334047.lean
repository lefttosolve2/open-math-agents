import OMAStatements.S_mo_334047
import Mathlib

open OMA.S_mo_334047

theorem OMA.solution : type_of% @OMA.S_mo_334047.main := by
  intro K inst n
  constructor
  · intro x
    refine ⟨∑ j, x j, ?_⟩
    funext i
    simp [Matrix.mulVec, dotProduct]
  · intro c
    refine ⟨Pi.single 0 c, ?_⟩
    funext i
    simp [Matrix.mulVec, dotProduct]