import OMAStatements.S_arxiv_2211_02778
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_02778.main := by
  intro d A B p q hp hpq x y h1 h2
  have := h1 y
  have := h2 x
  nlinarith
