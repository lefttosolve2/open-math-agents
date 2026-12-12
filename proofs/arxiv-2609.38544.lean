import OMAStatements.S_arxiv_2609_38544
import Mathlib

open OMA.S_arxiv_2609_38544 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38544.main := by
  intro r a b h1 h2 h3 h4 h5 c
  refine ⟨by linarith, by simp only [c]; nlinarith, by simp only [c]; nlinarith, by linarith, by linarith, by linarith⟩
