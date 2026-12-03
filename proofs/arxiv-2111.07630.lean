import OMAStatements.S_arxiv_2111_07630
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_07630.main := by
  intro u a b hu hb
  constructor
  · simp [dotProduct, crossProduct, Fin.sum_univ_three] at *
    nlinarith
  · simp [dotProduct, crossProduct, Fin.sum_univ_three] at *
    nlinarith
