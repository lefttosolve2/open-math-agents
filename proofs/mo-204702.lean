import OMAStatements.S_mo_204702
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_204702.main := by
  intro α _ f p hf
  simp [hf]
