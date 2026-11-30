import Mathlib

/-!
# When the minimum-width enclosure of a triangle can be a disk

MathOverflow 403485, answer 403527, gives the longest-side bound and
identifies the disk case for a right or obtuse triangle. The angle
inequality in the answer is reversed relative to its stated obtuse case.
https://mathoverflow.net/a/403527

A disk with the given side as diameter contains the triangle exactly
when the opposite angle is at least a right angle. In that case its width
is the least possible among convex constant-width enclosures.
-/

namespace OMA.S_mo_403485

open scoped EuclideanGeometry RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def HasConstantWidth (K : Set Plane) (w : ℝ) : Prop :=
  ∀ u : Plane, ‖u‖ = 1 →
    (∃ x ∈ K, ∃ y ∈ K, ⟪u, x - y⟫ = w) ∧
      ∀ x ∈ K, ∀ y ∈ K, ⟪u, x - y⟫ ≤ w

theorem main : ∀ (t : Affine.Triangle ℝ Plane),
    let a := t.points 0
    let b := t.points 1
    let c := t.points 2
    let d := dist a b
    let T := convexHull ℝ (Set.range t.points)
    let D := Metric.closedBall (midpoint ℝ a b) (d / 2)
    let widths := {w | ∃ K, Convex ℝ K ∧ T ⊆ K ∧ HasConstantWidth K w}
    (T ⊆ D ↔ Real.pi / 2 ≤ ∠ a c b) ∧
      d ∈ lowerBounds widths ∧
      (Real.pi / 2 ≤ ∠ a c b →
        HasConstantWidth D d ∧ IsLeast widths d) := by
  sorry

end OMA.S_mo_403485
