import OMAStatements.S_arxiv_2003_14199
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14199.main := by
  intro A N box pred distance localCost central consensus feasible x
  refine ⟨rfl, ?_⟩
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨⟨hx, rfl⟩, ?_⟩
    rw [isMinOn_iff] at hmin ⊢
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    simp only at hy hz
    subst hz
    exact hmin y hy
  · rintro ⟨hf, hmin⟩
    refine ⟨hf.1, ?_⟩
    rw [isMinOn_iff] at hmin ⊢
    intro y hy
    exact hmin (y, OMA.S_arxiv_2003_14199.positions y) ⟨hy, rfl⟩
