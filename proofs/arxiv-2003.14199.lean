import OMAStatements.S_arxiv_2003_14199
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14199.main := by

  intro A N box pred distance localCost central consensus feasible x
  refine ⟨rfl, ?_⟩
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨⟨hx, rfl⟩, ?_⟩
    rw [isMinOn_iff]
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    dsimp only at hy hz
    subst hz
    exact isMinOn_iff.mp hmin y hy
  · rintro ⟨⟨hx, _⟩, hmin⟩
    refine ⟨hx, ?_⟩
    rw [isMinOn_iff]
    intro y hy
    exact isMinOn_iff.mp hmin (y, OMA.S_arxiv_2003_14199.positions y) ⟨hy, rfl⟩
