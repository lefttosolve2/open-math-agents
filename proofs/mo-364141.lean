import OMAStatements.S_mo_364141
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364141.main := by
  intro C hC
  have h1 : ∀ ρ : ℝ, (∫ r : ℝ in 0..ρ, r) ^ 2 / ρ = ρ ^ 3 / 4 := by
    intro ρ
    rw [integral_id]
    by_cases h : ρ = 0
    · subst h; simp
    · field_simp
      ring
  simp only [h1] at hC
  rw [intervalIntegral.integral_div, integral_pow, integral_id] at hC
  norm_num at hC
  linarith
