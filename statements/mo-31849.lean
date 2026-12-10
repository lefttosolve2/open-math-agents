import Mathlib

namespace OMA.S_mo_31849

/-- Fundamental Theorem of Calculus (Lebesgue integral form): if `f : ℝ → ℝ` has derivative `f'`
at every point of `uIcc a b` and `f'` is interval-integrable on `a..b`, then
`∫ y in a..b, f' y = f b - f a`. -/
theorem main :
    ∀ {a b : ℝ} {f f' : ℝ → ℝ},
      (∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x) →
      IntervalIntegrable f' MeasureTheory.volume a b →
      ∫ y in a..b, f' y = f b - f a := by
  sorry

end OMA.S_mo_31849
