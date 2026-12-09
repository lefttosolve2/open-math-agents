import Mathlib

/-! Closedness of the subspace does not suffice for the proposed metric
extension for locally compact metrizable factors. A continuous distance
can grow along points escaping in one coordinate, while continuity and the
fixed slice metric bound every candidate extension. Each slice of the
closed subspace is uniformly coarsely dense.

Source: https://mathoverflow.net/questions/285978
-/

namespace OMA.S_mo_285978

def ContinuousMetric {X : Type} [TopologicalSpace X] (d : X → X → ℝ) : Prop :=
  Continuous (fun p : X × X => d p.1 p.2) ∧
    (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z)

theorem main :
    ∀ (Y P : Type) [MetricSpace Y] [LocallyCompactSpace Y]
      [TopologicalSpace P] [TopologicalSpace.MetrizableSpace P] [LocallyCompactSpace P]
      (Z : Set (Y × P)), IsClosed Z →
      (∃ R : ℝ, 0 ≤ R ∧ ∀ (y : Y) (p : P), ∃ z : Z, z.1.2 = p ∧ dist y z.1.1 ≤ R) →
      ∀ d : Z → Z → ℝ,
      ContinuousMetric d →
      (∀ x y : Z, x.1.2 = y.1.2 → d x y = dist x.1.1 y.1.1) →
      ∃ D : (Y × P) → (Y × P) → ℝ, ContinuousMetric D ∧
        (∀ x y : Y, ∀ p : P, D (x, p) (y, p) = dist x y) ∧
        ∀ x y : Z, d x y ≤ D x y := by sorry

end OMA.S_mo_285978
