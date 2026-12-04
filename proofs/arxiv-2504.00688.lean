import OMAStatements.S_arxiv_2504_00688

open OMA.S_arxiv_2504_00688 MeasureTheory
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00688.main := by
  intro Ω V _ _ _ μ τ hτ ρ₀ ρ₁ v₀ v₁ h₀ h₁
  have he (x : Ω) :
      ⟪(step τ (ρ₀ x) (ρ₁ x) / 2) • v₁ x +
        ρ₀ x • step τ (v₀ x) (v₁ x), v₁ x⟫_ℝ =
        (kinetic (ρ₁ x) (v₁ x) - kinetic (ρ₀ x) (v₀ x)) / τ +
        τ * kinetic (ρ₀ x) (step τ (v₀ x) (v₁ x)) := by
    simp only [step, kinetic, smul_eq_mul, inner_add_left, real_inner_smul_left, inner_sub_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ),
      norm_sub_sq_real]
    field_simp
    rw [norm_sub_sq_real, real_inner_comm (v₀ x) (v₁ x)]
    ring
  simp_rw [he]
  exact integral_add h₀ h₁
