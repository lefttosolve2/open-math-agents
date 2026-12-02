import OMAStatements.S_mo_500718
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_500718.main := by
  exact fun n v => Matrix.det_vandermonde v
