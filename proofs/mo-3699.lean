import OMAStatements.S_mo_3699
import Mathlib

-- Multiply through by cos θ > 0: the left side becomes cos (φ - θ) <= 1. For φ = θ it
-- is cos^2 + sin^2 = 1.

theorem OMA.solution : type_of% @OMA.S_mo_3699.main := by
  intro θ φ hθ
  constructor
  · rw [le_div_iff₀ hθ]
    have h1 : (Real.cos φ + Real.sin φ * (Real.sin θ / Real.cos θ)) * Real.cos θ
        = Real.cos (φ - θ) := by
      rw [Real.cos_sub]
      field_simp
    rw [h1]
    exact Real.cos_le_one _
  · intro hφ
    rw [eq_div_iff hφ.ne']
    have h2 : (Real.cos φ + Real.sin φ * (Real.sin φ / Real.cos φ)) * Real.cos φ
        = Real.cos φ ^ 2 + Real.sin φ ^ 2 := by
      field_simp
    rw [h2, Real.cos_sq_add_sin_sq]
