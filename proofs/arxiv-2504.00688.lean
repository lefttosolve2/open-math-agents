import OMAStatements.S_arxiv_2504_00688
import Mathlib
open MeasureTheory OMA.S_arxiv_2504_00688
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00688.main := by
  intro Ω V _ _ _ μ τ hτ ρ₀ ρ₁ v₀ v₁ hA hB
  rw [← integral_add hA hB]
  congr 1
  funext x
  simp only [step, kinetic, smul_eq_mul, inner_add_left, real_inner_smul_left,
    inner_sub_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hτ), mul_pow]
  field_simp
  rw [← real_inner_self_eq_norm_sq (v₁ x - v₀ x)]
  simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm (v₁ x) (v₀ x)]
  ring
