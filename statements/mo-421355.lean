import Mathlib

/-!
Source: https://mathoverflow.net/questions/421355

The question asks when the integrals of the scalar products of an integrable
vector field with all measurable choices from a fixed compact action set form
a compact subset of the reals. Every probability measure suffices. We state
the result for an arbitrary measurable space, since no topology on the
underlying sample space is needed. An A-valued choice is a function to the
subtype A. Almost-everywhere measurability allows selections measurable for
the completed measure, and measurable representatives give the same integrals.

The posted MathOverflow answer appeals to compactness of the integral of a
closed-valued, integrably bounded correspondence.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_421355

open MeasureTheory Set
open scoped RealInnerProductSpace

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem main : ∀ (d : ℕ) (X : Type) [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (A : Set (E d)), IsCompact A →
    ∀ v : X → E d, Integrable v μ →
    IsCompact {s : ℝ | ∃ f : X → A, AEMeasurable f μ ∧
      s = ∫ x, ⟪(f x : E d),v x⟫ ∂μ} := by
  sorry

end OMA.S_mo_421355
