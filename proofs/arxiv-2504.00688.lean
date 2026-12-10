import OMAStatements.S_arxiv_2504_00688
import Mathlib

open OMA.S_arxiv_2504_00688

namespace OMA.P_arxiv_2504_00688

open MeasureTheory
open scoped InnerProductSpace

theorem pointwise {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (τ : ℝ) (hτ : 0 < τ) (a b : ℝ) (u w : V) :
    ⟪(step τ a b / 2) • w + a • step τ u w, w⟫_ℝ =
      (kinetic b w - kinetic a u) / τ +
      τ * kinetic a (step τ u w) := by
  unfold step kinetic
  have hne : τ ≠ 0 := ne_of_gt hτ
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    norm_smul, inner_sub_left, real_inner_self_eq_norm_sq, mul_pow, norm_sub_sq_real,
    real_inner_comm u w, smul_eq_mul]
  rw [Real.norm_eq_abs, sq_abs]
  field_simp
  ring

theorem solution_main : type_of% @OMA.S_arxiv_2504_00688.main := by
  intro Ω V _ _ _ μ τ hτ ρ₀ ρ₁ v₀ v₁ hf hg
  rw [← integral_add hf hg]
  congr 1
  funext x
  exact pointwise τ hτ (ρ₀ x) (ρ₁ x) (v₀ x) (v₁ x)

end OMA.P_arxiv_2504_00688

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00688.main :=
  OMA.P_arxiv_2504_00688.solution_main
