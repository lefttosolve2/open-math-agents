import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Fourier asymptotics of the quartic Gaussian

MathOverflow question 366816
https://mathoverflow.net/questions/366816/what-is-the-asymptotics-of-the-fourier-transform-of-exp-x4-for-large-wave
The leading term is from John P. Boyd, https://doi.org/10.1016/j.amc.2014.05.001.
Credit: @deepqntm
-/

namespace OMA.S_mo_366816

open Filter MeasureTheory
open scoped Asymptotics

private noncomputable def integrand (k x : ℝ) : ℂ :=
  (Real.exp (-(x ^ 4)) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

private noncomputable def decayRate : ℝ := 3 * (2 : ℝ) ^ (1 / 3 : ℝ) / 16

private noncomputable def envelope (k : ℝ) : ℝ :=
  k ^ (-(1 / 3) : ℝ) * Real.exp (-decayRate * k ^ (4 / 3 : ℝ))

private noncomputable def leadingTerm (k : ℝ) : ℝ :=
  (2 : ℝ) ^ (7 / 6 : ℝ) * Real.sqrt (Real.pi / 3) * envelope k *
    Real.cos (Real.sqrt 3 * decayRate * k ^ (4 / 3 : ℝ) - Real.pi / 6)

/-- The Fourier integral with phase $e^{ikx}$ has the leading term reported in
the discussion of the question. The error is little-$o$ of its positive
envelope as $k\to+\infty$, which remains meaningful at zeros of the cosine. -/
theorem main :
    (∀ k : ℝ, Integrable (integrand k)) ∧
    (fun k : ℝ => (∫ x : ℝ, integrand k x) - (leadingTerm k : ℂ)) =o[atTop] envelope := by
  sorry

end OMA.S_mo_366816
