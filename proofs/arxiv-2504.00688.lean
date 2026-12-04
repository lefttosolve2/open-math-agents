import OMAStatements.S_arxiv_2504_00688
import Mathlib

/-!
A discrete kinetic-energy identity. Pointwise, with `a = ρ₀, b = ρ₁, u = v₀, w = v₁`,
`⟨((b - a)/(2τ)) w + (a/τ)(w - u), w⟩ = (b‖w‖²/2 - a‖u‖²/2)/τ + τ · (a/2) ‖(w - u)/τ‖²`,
as one checks by expanding `‖w - u‖² = ‖w‖² - 2⟨u, w⟩ + ‖u‖²`. The integral of the left side is
therefore the integral of a sum of two integrable functions, which splits.
-/

open MeasureTheory OMA.S_arxiv_2504_00688
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00688.main := by
  intro Ω V _ _ _ μ τ hτ ρ₀ ρ₁ v₀ v₁ hf hg
  rw [← integral_add hf hg]
  congr 1
  funext x
  have hτ0 : τ ≠ 0 := hτ.ne'
  simp only [kinetic, step]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    inner_sub_left, real_inner_self_eq_norm_sq, norm_smul, mul_pow, norm_sub_sq_real,
    Real.norm_eq_abs, sq_abs]
  rw [real_inner_comm (v₀ x) (v₁ x)]
  simp only [smul_eq_mul]
  field_simp
  ring
