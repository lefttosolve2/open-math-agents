import Mathlib

/-!
# Are there 100 points that are part of every half-density part of the plane?

Source: https://mathoverflow.net/questions/460882
Credit: @nlhoahiep

Question, as the source states it: "Is there a configuration P that consists of 100 points of the
plane such that every X ⊂ ℝ² whose density is half contains an isometric copy of P? I am
deliberately being vague about what I mean by density half, but the definition should include the
Lebesgue-measure and some limit."

Conventions (standard readings, consistent with the source):
* The Euclidean plane ℝ² is modeled as `EuclideanSpace ℝ (Fin 2)`, which carries both the
  Euclidean (ℓ²) metric and two-dimensional Lebesgue measure (`MeasureTheory.volume`).
* A configuration of 100 points of the plane is a finite set `P : Finset (EuclideanSpace ℝ (Fin 2))`
  of cardinality `P.card = 100` (100 distinct points).
* "Density is half" is formalized as `HasDensity X (1 / 2)`: `X` is Lebesgue measurable
  (`NullMeasurableSet X volume`, i.e. measurable for the completion of `volume`; such a set
  differs from a Borel set by a null set) and the radial Lebesgue density
  `volume (X ∩ Metric.ball 0 R) / volume (Metric.ball 0 R)` converges to `1 / 2` as `R → ∞`
  (`Filter.atTop`). The source is deliberately vague here ("the definition should include the
  Lebesgue-measure and some limit"); this natural-density-along-balls reading is a choice.
  Other readings (squares instead of balls, upper density `≥ 1/2`, upper Banach density) give
  possibly different statements; no equivalence between them is claimed.
* An isometric copy of `P` contained in `X` is the image of `P` under a global isometry of the
  Euclidean plane, `f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)` (allowing rotations,
  translations, and reflections), with `∀ p ∈ P, f p ∈ X`. Every distance-preserving map from a
  subset of ℝ² into ℝ² extends to such an `IsometryEquiv`.

`main` states the positive answer.
-/

namespace OMA.S_mo_460882

open MeasureTheory

/-- A Lebesgue-measurable subset `X` of the Euclidean plane has radial Lebesgue density `d`
if the proportion of `Metric.ball 0 R` occupied by `X` converges to `d` as `R → ∞`. -/
def HasDensity (X : Set (EuclideanSpace ℝ (Fin 2))) (d : ℝ) : Prop :=
  NullMeasurableSet X volume ∧
    Filter.Tendsto
      (fun R : ℝ =>
        (volume (X ∩ Metric.ball 0 R)).toReal /
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)).toReal)
      Filter.atTop (nhds d)

theorem main :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = 100 ∧
        ∀ X : Set (EuclideanSpace ℝ (Fin 2)),
          HasDensity X (1 / 2) →
            ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2),
              ∀ p ∈ P, f p ∈ X := by
  sorry

end OMA.S_mo_460882
