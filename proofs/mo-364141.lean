import OMAStatements.S_mo_364141
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364141.main := by
  intro C h
  have h1 : ∀ ρ : ℝ, (∫ r : ℝ in (0 : ℝ)..ρ, r) = ρ ^ 2 / 2 := by
    intro ρ
    rw [integral_id]
    ring
  have h2 : (fun ρ : ℝ => (∫ r : ℝ in (0 : ℝ)..ρ, r) ^ 2 / ρ) = fun ρ => ρ ^ 3 / 4 := by
    funext ρ
    rw [h1]
    by_cases hρ : ρ = 0
    · subst hρ
      simp
    · field_simp <;> ring
  have h3 : (∫ ρ : ℝ in (0 : ℝ)..1, (∫ r : ℝ in (0 : ℝ)..ρ, r) ^ 2 / ρ) = 1 / 16 := by
    rw [h2, intervalIntegral.integral_div, integral_pow]
    norm_num
  rw [h3, h1 1] at h
  norm_num at h
  linarith
