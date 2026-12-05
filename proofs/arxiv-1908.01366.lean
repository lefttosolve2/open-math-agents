import OMAStatements.S_arxiv_1908_01366
import Mathlib

open CategoryTheory

universe u

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_01366.main := by
  intro P Q _ _ α
  exact ⟨Over.mapPullbackAdj (nerveMap α.toFunctor)⟩
