import OMAStatements.S_arxiv_2504_00688
import Mathlib

/-!
The two integrals on the right add up to the integral of the sum, and the integrands agree
pointwise: with `a = ‖v₁‖²`, `b = ‖v₀‖²`, `c = ⟪v₀, v₁⟫`, both sides equal
`(ρ₁ a + ρ₀ a - 2 ρ₀ c) / (2 τ)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00688.main := by
  intro Ω V _ _ _ μ τ hτ ρ₀ ρ₁ v₀ v₁ h1 h2
  rw [← MeasureTheory.integral_add h1 h2]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [OMA.S_arxiv_2504_00688.kinetic, OMA.S_arxiv_2504_00688.step]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    inner_sub_left, real_inner_self_eq_norm_sq, norm_smul, mul_pow, norm_sub_sq_real,
    Real.norm_eq_abs, sq_abs, smul_eq_mul, real_inner_comm (v₀ x) (v₁ x)]
  have hτ' := hτ.ne'
  linear_combination (-(ρ₀ x / 2) * τ⁻¹
    * (‖v₁ x‖ ^ 2 - 2 * inner ℝ (v₀ x) (v₁ x) + ‖v₀ x‖ ^ 2)) * (mul_inv_cancel₀ hτ')
