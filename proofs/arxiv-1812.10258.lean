import OMAStatements.S_arxiv_1812_10258
import Mathlib

open OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10258.main := by
  intro R _ a c c' h
  subst c
  dsimp
  constructor
  · ext <;> simp [OMA.S_arxiv_1812_10258.changeCoordinates]
  constructor
  · intro x y
    ext <;> simp [OMA.S_arxiv_1812_10258.changeCoordinates,
      OMA.S_arxiv_1812_10258.multiply] <;> push_cast <;> ring
  constructor
  · intro x
    ext <;> simp [OMA.S_arxiv_1812_10258.tensorChange,
      OMA.S_arxiv_1812_10258.comultiply,
      OMA.S_arxiv_1812_10258.changeCoordinates] <;> push_cast <;> ring
  constructor
  · intro x
    simp [OMA.S_arxiv_1812_10258.changeCoordinates]
  · intro b x
    ext <;> simp [OMA.S_arxiv_1812_10258.changeCoordinates] <;> ring
