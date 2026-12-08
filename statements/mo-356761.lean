import Mathlib

/-!
# Continuously parametrized densities of a measure-valued map
Source: https://mathoverflow.net/questions/356761
The asker wants a reasonable condition on a measurable map `g : X → P(Y)` that is equivalent to,
or implies, the existence of a (measurable) density family `h(x, y)` which is continuous in `x`.
We show: (1) if the measures `g x` admit measurable densities `f x` with respect to a common measure
`μ` such that `x ↦ f x y` is continuous for `μ`-almost every `y`, then `g` is continuous in total
variation (uniformly over measurable sets); this is Scheffe's lemma. (2) The converse fails:
on `X = [0,1]`, `Y = ℝ`, `μ` = Lebesgue measure on `[0,1]`, the map `g x` with density
`1 + 1_{y ≤ x} - x` is a total-variation continuous map of probability measures with
no density family continuous in `x` for almost every `y`. So total variation continuity is the
natural necessary condition and it is not sufficient.
-/

namespace OMA.S_mo_356761

open MeasureTheory Set
open scoped ENNReal

/-- Continuity of `g` for the total variation distance (uniform over measurable sets). -/
def TVContinuous {X Y : Type} [PseudoMetricSpace X] [MeasurableSpace Y]
    (g : X → Measure Y) : Prop :=
  ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ x', dist x' x < δ → ∀ A, MeasurableSet A →
    |(g x' A).toReal - (g x A).toReal| ≤ ε

/-- `g` has measurable densities with respect to `μ` that are continuous in the parameter
for `μ`-almost every `y`. -/
def HasContDensity {X Y : Type} [PseudoMetricSpace X] [MeasurableSpace Y]
    (μ : Measure Y) (g : X → Measure Y) : Prop :=
  ∃ f : X → Y → ℝ≥0∞, (∀ x, Measurable (f x)) ∧ (∀ x, g x = μ.withDensity (f x)) ∧
    ∀ᵐ y ∂μ, Continuous fun x => f x y

theorem main :
    (∀ (X Y : Type) [PseudoMetricSpace X] [MeasurableSpace Y] (μ : Measure Y)
        (g : X → Measure Y), (∀ x, IsProbabilityMeasure (g x)) → HasContDensity μ g →
        TVContinuous g) ∧
    (∃ g : Icc (0:ℝ) 1 → Measure ℝ, (∀ x, IsProbabilityMeasure (g x)) ∧
      (∀ x, g x ≪ volume.restrict (Icc (0:ℝ) 1)) ∧ TVContinuous g ∧
      ¬ HasContDensity (volume.restrict (Icc (0:ℝ) 1)) g) := by
  sorry

end OMA.S_mo_356761
