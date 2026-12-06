import OMAStatements.S_mo_450524
import Mathlib

/-!
The common term Z cancels, so the integrand is the constant exp(-ell*t)*|x-y|, whose integral against
a probability measure is itself.
-/

theorem OMA.solution : type_of% @OMA.S_mo_450524.main := by
  intro Ω _ μ _ Z ell t x y
  have h : ∀ ω, |(Real.exp (-ell*t)*x + Z ω) - (Real.exp (-ell*t)*y + Z ω)|
      = Real.exp (-ell*t) * |x-y| := by
    intro ω
    rw [show (Real.exp (-ell*t)*x + Z ω) - (Real.exp (-ell*t)*y + Z ω)
        = Real.exp (-ell*t) * (x-y) by ring, abs_mul, abs_of_pos (Real.exp_pos _)]
  simp only [h, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
