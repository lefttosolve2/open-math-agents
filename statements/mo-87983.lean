import Mathlib

/-!
# Completeness of Borel measure

Source: https://mathoverflow.net/questions/87983
-- Credit: @max-otc

Question: let `X` be a compact Hausdorff space and `μ` a finite Borel measure without atoms
which is outer regular with respect to open sets and inner regular with respect to compact
sets. Can such a measure be complete?

The claim stated here is the asker's hoped-for positive answer: such a space and measure
exist with `μ` complete on the Borel σ-algebra (every subset of a `μ`-null Borel set is
Borel). The answer shows this is impossible.

Conventions: `μ` is required to be nonzero, since otherwise the zero measure on a point
would trivially qualify. "Without atoms" is `NoAtoms μ` (`μ {x} = 0` for all `x`). Outer
regularity is `Measure.OuterRegular`, and inner regularity with respect to compact sets is
`Measure.InnerRegular`. Completeness says that any subset of a Borel `μ`-null set is
measurable.
-/

namespace OMA.S_mo_87983

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (μ : MeasureTheory.Measure X),
      MeasureTheory.IsFiniteMeasure μ ∧ μ ≠ 0 ∧ MeasureTheory.NoAtoms μ ∧
      μ.OuterRegular ∧ μ.InnerRegular ∧
      (∀ s t : Set X, MeasurableSet t → μ t = 0 → s ⊆ t → MeasurableSet s) := by
  sorry

end OMA.S_mo_87983
