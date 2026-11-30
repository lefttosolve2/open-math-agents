import OMAStatements.S_arxiv_2406_14346
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_14346.main := by
  intro C _ h A B X f α β
  obtain ⟨Y1, u, v, h1⟩ := h f α
  obtain ⟨Y, u', w, h2⟩ := h f (CategoryTheory.CategoryStruct.comp β v)
  refine ⟨Y, CategoryTheory.CategoryStruct.comp v w, CategoryTheory.CategoryStruct.comp u w, u', ?_, ?_⟩
  · rw [← CategoryTheory.Category.assoc, ← h1, CategoryTheory.Category.assoc]
  · rw [h2, CategoryTheory.Category.assoc]
