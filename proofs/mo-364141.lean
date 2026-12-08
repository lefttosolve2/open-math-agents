import OMAStatements.S_mo_364141
import Mathlib

/-!
# Proof of mo-364141

Evaluates `∫ r in 0..ρ, r = ρ ^ 2 / 2` via `integral_id`, computes
`∫ ρ in 0..1, (ρ ^ 2 / 2) ^ 2 / ρ = ∫ ρ in 0..1, ρ ^ 3 / 4 = 1 / 16` via a.e. congruence
on `Set.Ioc 0 1` and `integral_pow`, and deduces `1 ≤ C` from `4 * (1 / 16) + (1 / 2) ^ 2 ≤ C * (1 / 2)`.
-/

open OMA.S_mo_364141

theorem OMA.solution : type_of% @OMA.S_mo_364141.main := by
  intro C hC
  have hr1 : (∫ r : ℝ in (0 : ℝ)..1, r) = 1 / 2 := by
    rw [integral_id]
    norm_num
  have hint_rho : ∀ ρ : ℝ, (∫ r : ℝ in (0 : ℝ)..ρ, r) = ρ ^ 2 / 2 := by
    intro ρ
    rw [integral_id]
    ring
  have heq : (∫ ρ : ℝ in (0 : ℝ)..1, (∫ r : ℝ in (0 : ℝ)..ρ, r) ^ 2 / ρ) =
      (∫ ρ : ℝ in (0 : ℝ)..1, ρ ^ 3 / 4) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun ρ hρ => ?_)
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hρ
    have hρ0 : ρ ≠ 0 := ne_of_gt hρ.1
    rw [hint_rho ρ]
    field_simp [hρ0]
    ring
  have houter : (∫ ρ : ℝ in (0 : ℝ)..1, (∫ r : ℝ in (0 : ℝ)..ρ, r) ^ 2 / ρ) = 1 / 16 := by
    rw [heq, intervalIntegral.integral_div, integral_pow]
    norm_num
  rw [houter, hr1] at hC
  linarith
