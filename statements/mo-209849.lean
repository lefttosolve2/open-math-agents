import Mathlib

/-! # Tail bounds for suprema of random processes
Source: https://mathoverflow.net/questions/209849

Negative answer under the variance-only assumptions: at every nonnegative
threshold there is a finite process with variances at most one whose maximum
deviates from its expectation beyond that threshold with probability one.
Thus no tail bound depending only on the threshold and tending to zero can
hold uniformly over such non-Gaussian processes and their index-set sizes.
The construction does not assert independence, which the question does not assume.
-/
namespace OMA.S_mo_209849
open MeasureTheory ProbabilityTheory

theorem main : ∀ t : ℝ, 0 ≤ t →
    ∃ (n : ℕ) (_ : NeZero n) (Ω : Type) (m : MeasurableSpace Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (X : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i) ∧ MemLp (X i) 2 μ ∧ variance (X i) μ ≤ 1) ∧
      (let M := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)
       μ {ω | t < |M ω - ∫ x, M x ∂μ|} = 1) := by sorry

end OMA.S_mo_209849
