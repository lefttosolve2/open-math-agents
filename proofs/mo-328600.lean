import OMAStatements.S_mo_328600
import Mathlib

-- Problem: mo-328600, det of the scalar 2 x 2 matrix x is x^2, and x y = 0 = x z iff x = 0 or y = z = 0
-- Upstream: formal-conjectures statements/mo-328600.lean:0 (declaration OMA.S_mo_328600.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_328600.main := by
  intro x y z
  have hdet : (!![x, 0; 0, x] : Matrix (Fin 2) (Fin 2) ℂ).det = x ^ 2 := by
    rw [Matrix.det_fin_two_of]
    ring
  refine ⟨hdet, fun hx => ?_, ?_⟩
  · rw [hdet]
    exact pow_ne_zero 2 hx
  · constructor
    · rintro ⟨h1, h2⟩
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr ⟨(mul_eq_zero.mp h1).resolve_left hx, (mul_eq_zero.mp h2).resolve_left hx⟩
    · rintro (hx | ⟨hy, hz⟩)
      · simp [hx]
      · simp [hy, hz]
