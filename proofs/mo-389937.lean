import OMAStatements.S_mo_389937
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_389937.main := by
  intro H _ _ u p μ _ γ hγ hsupp hmass hrep t ht
  have h1 : ‖u t - p‖ ^ 2 ≤ (Real.exp (-γ * t) * ‖u 0 - p‖) ^ 2 := by
    rw [hrep t ht, mul_pow, ← hmass]
    calc ∫ x : ℝ, Real.exp (-2 * t * x) ∂μ
        ≤ ∫ _x : ℝ, Real.exp (-2 * t * γ) ∂μ := by
          apply integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall fun x => (Real.exp_pos _).le
          · exact integrable_const _
          · filter_upwards [hsupp] with x hx
            apply Real.exp_le_exp.mpr
            nlinarith
      _ = Real.exp (-γ * t) ^ 2 * μ.real Set.univ := by
          rw [integral_const, smul_eq_mul, ← Real.exp_nat_mul]
          ring_nf
  have h2 : 0 ≤ Real.exp (-γ * t) * ‖u 0 - p‖ := by positivity
  have h3 : 0 ≤ ‖u t - p‖ := norm_nonneg _
  nlinarith
