import OMAStatements.S_mo_266356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266356.main := by
  classical
  intro V E incident color h
  constructor
  · intro v
    exact h v 0
  · intro v
    obtain ⟨e₁, he₁, hu₁⟩ := h v 1
    obtain ⟨e₂, he₂, hu₂⟩ := h v 2
    have hne : e₁ ≠ e₂ := by
      intro he
      have hc : (1 : Fin 3) = 2 := by
        rw [← he₁.2, ← he₂.2, he]
      exact (by decide : (1 : Fin 3) ≠ 2) hc
    refine ⟨e₁, e₂, hne, he₁.1, he₂.1, ?_⟩
    intro e
    constructor
    · intro he
      have hc : color e ≠ 0 := he.2
      have cases3 : ∀ c : Fin 3, c ≠ 0 → c = 1 ∨ c = 2 := by decide
      rcases cases3 (color e) hc with hce | hce
      · left
        apply hu₁
        exact ⟨he.1, hce⟩
      · right
        apply hu₂
        exact ⟨he.1, hce⟩
    · intro hor
      rcases hor with rfl | rfl
      · exact ⟨he₁.1, by rw [he₁.2]; decide⟩
      · exact ⟨he₂.1, by rw [he₂.2]; decide⟩
