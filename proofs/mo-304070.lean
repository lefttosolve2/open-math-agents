import OMAStatements.S_mo_304070
import Mathlib

open OMA.S_mo_304070

theorem OMA.solution : type_of% @OMA.S_mo_304070.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    unfold pairing
    ring
  · intro u v w
    simp [pairing, mul] <;> ring
  · intro u h
    funext i
    fin_cases i
    · simpa [pairing] using h ![0, 0, 0, 1]
    · simpa [pairing] using h ![0, 0, 1, 0]
    · simpa [pairing] using h ![0, 1, 0, 0]
    · simpa [pairing] using h ![1, 0, 0, 0]
