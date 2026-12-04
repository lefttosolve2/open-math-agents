import OMAStatements.S_mo_172798
import Mathlib

-- Expand the 2x2 determinant; the k^2 terms cancel because the perturbation has rank one.

theorem OMA.solution : type_of% @OMA.S_mo_172798.main := by
  intro a b c d k x y
  simp [Matrix.det_fin_two]
  ring
