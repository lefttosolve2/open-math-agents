import Mathlib

/-!
# No translation-invariant locally finite measure on C([0,1])
Source: https://mathoverflow.net/questions/339934
The asker wants a reasonably natural translation-invariant measure on E = C([0,1], R) for which
"almost all" functions are nowhere differentiable. The claim below shows that no non-trivial such
measure exists: every Borel measure on E that is invariant under translation and locally finite
(finite on a neighbourhood of every point; in particular any Haar-type measure) is the zero measure.
So there is no analogue of Lebesgue measure on E, and statement 2) cannot be formulated with one.
(This is the classical fact that infinite-dimensional Banach spaces carry no Haar measure.)
-/

namespace OMA.S_mo_339934

theorem main : ∀ (m : MeasurableSpace C(Set.Icc (0:ℝ) 1, ℝ)) (_ : @BorelSpace C(Set.Icc (0:ℝ) 1, ℝ) _ m)
    (μ : @MeasureTheory.Measure C(Set.Icc (0:ℝ) 1, ℝ) m),
    @MeasureTheory.Measure.IsAddLeftInvariant C(Set.Icc (0:ℝ) 1, ℝ) m _ μ →
    @MeasureTheory.IsLocallyFiniteMeasure C(Set.Icc (0:ℝ) 1, ℝ) m _ μ → μ = 0 := by
  sorry

end OMA.S_mo_339934
