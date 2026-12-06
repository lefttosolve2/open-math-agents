import OMAStatements.S_mo_135078
import Mathlib.Tactic

/-!
# Proof for MO 135078 (The one-variable circular-difference integral)

For `a ≠ 0`, `F t = Complex.exp (a * t) / a` has derivative `Complex.exp (a * t)` everywhere on
`ℝ`, so the fundamental theorem of calculus on `[0, T]` gives `(Complex.exp (a * T) - 1) / a`.
The constant integral `∫ _ in 0..T, (1 : ℂ)` evaluates to `T`.
-/

/-- Proves `OMA.S_mo_135078.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_135078.main := by
  constructor
  · intro a ha T
    let F : ℝ → ℂ := fun t => Complex.exp (a * (t : ℂ)) / a
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F (Complex.exp (a * (t : ℂ))) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ => a * (x : ℂ)) a t := by
        simpa using (hasDerivAt_id t).ofReal_comp.const_mul a
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp (a * (x : ℂ)))
          (Complex.exp (a * (t : ℂ)) * a) t := hlin.cexp
      have hdiv := hexp.div_const a
      simpa [F, mul_div_cancel_right₀ _ ha] using hdiv
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (a * (t : ℂ))) MeasureTheory.volume 0 T := by
      refine Continuous.intervalIntegrable ?_ 0 T
      exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  · intro T
    simp [intervalIntegral.integral_const]
