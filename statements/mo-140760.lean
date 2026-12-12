import Mathlib

/-!
# Sequential Prokhorov criterion for finite signed Borel measures

Source: https://mathoverflow.net/questions/140760
Reference: V. I. Bogachev, Measure Theory, Vol. II, Theorem 8.6.2.

This is the countably additive Borel-measure formulation in the edited
question. Narrow convergence is tested on all bounded continuous real
functions. Tightness for a signed family is tightness of its total
variations, including both parts of each Jordan decomposition.
-/

namespace OMA.S_mo_140760

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable def evaluate {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : SignedMeasure X) (f : BoundedContinuousFunction X ℝ) : ℝ :=
  (∫ x, f x ∂μ.toJordanDecomposition.posPart) -
    (∫ x, f x ∂μ.toJordanDecomposition.negPart)

theorem main :
    ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
      [MeasurableSpace X] [BorelSpace X] (S : Set (SignedMeasure X)),
      (∀ a : ℕ → SignedMeasure X, (∀ n, a n ∈ S) →
        ∃ (μ : SignedMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
          ∀ f : BoundedContinuousFunction X ℝ, Tendsto (fun n => evaluate (a (φ n)) f) atTop (nhds (evaluate μ f))) ↔
      (∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ μ ∈ S, μ.totalVariation univ ≤ M) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ μ ∈ S, μ.totalVariation Kᶜ ≤ ε) := by
  sorry

end OMA.S_mo_140760
