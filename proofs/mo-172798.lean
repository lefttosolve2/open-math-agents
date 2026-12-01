import OMAStatements.S_mo_172798
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_172798.main := by
  intro a b c d k x y
  rw [Matrix.det_fin_two]
  change (a + k * (x * x)) * (d + k * (y * y)) -
    (b + k * (x * y)) * (c + k * (y * x)) = _
  ring
