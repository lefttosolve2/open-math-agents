import OMAStatements.S_mo_204702
import Mathlib

/-!
Every term is `exp (c * 0) = 1`, so the sum is the number of points.
-/

theorem OMA.solution : type_of% @OMA.S_mo_204702.main := by
  intro α _ f p hf
  simp [hf]
