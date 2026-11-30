import OMAStatements.S_mo_216211
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_216211.main := by
  intro a₁ a₂ b₁ b₂
  constructor
  · rintro ⟨x₁, x₂, h, h1, h2, h3, h4⟩
    exact le_trans (max_le h1 (by linarith)) (le_min h2 (by linarith))
  · intro h
    refine ⟨max a₁ (1 - b₂), 1 - max a₁ (1 - b₂), by ring, le_max_left _ _, h.trans (min_le_left _ _), ?_, ?_⟩
    · linarith [h.trans (min_le_right _ _)]
    · linarith [le_max_right a₁ (1 - b₂)]
