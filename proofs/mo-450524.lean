import OMAStatements.S_mo_450524
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_450524.main := by
  intro Ω hΩ μ hμ Z ell t x y
  have hpoint : ∀ ω : Ω,
      |(Real.exp (-ell*t)*x + Z ω) - (Real.exp (-ell*t)*y + Z ω)| =
        Real.exp (-ell*t) * |x-y| := by
    intro ω
    rw [show (Real.exp (-ell*t)*x + Z ω) - (Real.exp (-ell*t)*y + Z ω) =
        Real.exp (-ell*t) * (x-y) by ring]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  norm_num
