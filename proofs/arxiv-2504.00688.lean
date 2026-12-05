import OMAStatements.S_arxiv_2504_00688
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00688.main := by
  intro Ω V _ _ _ μ τ hτ ρ₀ ρ₁ v₀ v₁ h1 h2
  rw [← MeasureTheory.integral_add h1 h2]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hτ' : τ ≠ 0 := hτ.ne'
  have hN : inner ℝ (v₁ x) (v₁ x) = ‖v₁ x‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hc : inner ℝ (v₀ x) (v₁ x) = inner ℝ (v₁ x) (v₀ x) := real_inner_comm _ _
  have hsub : ‖τ⁻¹ • (v₁ x - v₀ x)‖ ^ 2 =
      (τ⁻¹) ^ 2 * (‖v₁ x‖ ^ 2 - 2 * inner ℝ (v₁ x) (v₀ x) + ‖v₀ x‖ ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real]
  simp only [OMA.S_arxiv_2504_00688.kinetic, OMA.S_arxiv_2504_00688.step, inner_add_left,
    real_inner_smul_left, inner_sub_left, smul_eq_mul, hN, hc, hsub]
  field_simp
  ring
