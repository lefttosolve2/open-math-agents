import OMAStatements.S_mo_132854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_132854.main := by
  intro E F _ _ _ _ J K ω η h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · intro e f hef
    by_cases he : e = 0
    · subst he
      have hf : f ≠ 0 := by
        rcases hef with h | h
        · exact absurd rfl h
        · exact h
      have := h2 f hf
      simp only [map_zero, LinearMap.zero_apply]
      linarith
    · have hpos := h1 e he
      by_cases hf : f = 0
      · subst hf
        simp only [map_zero, LinearMap.zero_apply]
        linarith
      · have := h2 f hf
        linarith
  · intro e₁ e₂ f₁ f₂
    rw [h3, h4]
