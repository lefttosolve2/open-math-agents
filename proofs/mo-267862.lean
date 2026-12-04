import OMAStatements.S_mo_267862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267862.main := by
  refine ⟨finRotate 3, !![1,0,0;0,1,1;0,0,1], !![1,1,0;0,1,0;0,0,1], !![1,1,0;0,1,0;0,0,1],
    ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · intro h
    have h2 := h.2.2 2 1 (by decide)
    revert h2
    decide +kernel
