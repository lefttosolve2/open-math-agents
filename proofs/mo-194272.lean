import OMAStatements.S_mo_194272
import Mathlib

open MeasureTheory

 theorem OMA.solution : type_of% @OMA.S_mo_194272.main := by
  constructor
  · intro v hv
    have hv' : v = 1 ∨ v = -1 := by grind
    exact hv'
  · intro a b
    rw [Real.volume_Icc]
    congr 1
    grind
