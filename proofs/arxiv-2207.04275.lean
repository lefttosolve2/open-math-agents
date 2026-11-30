import OMAStatements.S_arxiv_2207_04275
import Mathlib

open OMA.S_arxiv_2207_04275 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_04275.main := by
  intro A _ l e₁ e₂ χ
  fin_cases χ <;>
    simp only [Fin.sum_univ_seven] <;>
    simp (disch := decide) only [if_pos, if_neg] <;>
    simp [branch, characterClass] <;>
    abel
