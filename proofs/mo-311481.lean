import OMAStatements.S_mo_311481
import Mathlib

open OMA.S_mo_311481

theorem OMA.solution : type_of% @OMA.S_mo_311481.main := by
  intro f g h w hf hg hh hw hs
  by_cases hz : f = 0
  · simp [hz, hw]
  · simp only [hz, ↓reduceIte]
    refine ⟨mul_nonneg (div_nonneg hg hf) hw,
      mul_nonneg (div_nonneg hh hf) hw, ?_⟩
    have heq : (g/f*w)^2 + (h/f*w)^2 = ((g^2+h^2)/f^2)*w^2 := by
      field_simp
      <;> ring
    rw [heq, ← hs]
    field_simp