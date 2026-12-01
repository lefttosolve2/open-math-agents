import OMAStatements.S_arxiv_2602_08153
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_08153.main := by
  intro r c₁ c₂
  simp only [OMA.S_arxiv_2602_08153.contactOrder]
  ext <;> simp <;> ring
