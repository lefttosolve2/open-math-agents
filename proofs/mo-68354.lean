import OMAStatements.S_mo_68354
import Mathlib

-- Forward: direct. Backward: a = sqrt c11, b = sqrt c22; then
-- a * b = sqrt (c11 * c22) = sqrt (c12^2) = c12.

theorem OMA.solution : type_of% @OMA.S_mo_68354.main := by
  intro c₁₁ c₁₂ c₂₂
  constructor
  · rintro ⟨a, b, ha, hb, rfl, rfl, rfl⟩
    exact ⟨sq_nonneg a, mul_nonneg ha hb, sq_nonneg b, by ring⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨Real.sqrt c₁₁, Real.sqrt c₂₂, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
      Real.sq_sqrt h1, ?_, Real.sq_sqrt h3⟩
    rw [← Real.sqrt_mul h1, ← h4, Real.sqrt_sq h2]
