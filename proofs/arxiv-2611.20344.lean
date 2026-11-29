import OMAStatements.S_arxiv_2611_20344
import Mathlib

open OMA.S_arxiv_2611_20344

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_20344.main := by
  intro x m hx
  dsimp [up, down]
  omega