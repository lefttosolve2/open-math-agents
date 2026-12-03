import OMAStatements.S_arxiv_2003_14199
import Mathlib

open OMA.S_arxiv_2003_14199 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14199.main := by
  intro A N box pred distance localCost
  intro central consensus feasible x
  refine ⟨rfl, ?_⟩
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨⟨hx, rfl⟩, ?_⟩
    rw [isMinOn_iff] at hmin ⊢
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    change positions y = z at hz
    subst hz
    exact hmin y hy
  · rintro ⟨⟨hx, _⟩, hmin⟩
    refine ⟨hx, ?_⟩
    rw [isMinOn_iff] at hmin ⊢
    intro y hy
    exact hmin (y, positions y) ⟨hy, rfl⟩
