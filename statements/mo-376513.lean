import Mathlib

/-!
# The normalized continuous logarithm of a characteristic function

MathOverflow 376513, equation (1).
https://mathoverflow.net/questions/376513

An everywhere nonvanishing characteristic function of a probability measure on
the real line has a unique continuous logarithm that vanishes at the origin.
-/

open MeasureTheory

namespace OMA.S_mo_376513

theorem main :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ t : ℝ, charFun μ t ≠ 0) →
        ∃! f : C(ℝ, ℂ), f 0 = 0 ∧ ∀ t : ℝ, Complex.exp (f t) = charFun μ t := by
  sorry

end OMA.S_mo_376513
