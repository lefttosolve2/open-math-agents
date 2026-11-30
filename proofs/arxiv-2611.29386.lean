import OMAStatements.S_arxiv_2611_29386
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29386.main := by
  intro m
  exact Rat.isSquare_intCast_iff