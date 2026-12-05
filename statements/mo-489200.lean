import Mathlib

/-!
# Algebraic degree of a one-fold overlap maximum

Source: https://mathoverflow.net/questions/489200
Credit: @changeMa37

We formalize the maximum possible degree in a fixed-point model of the question. The
rectangle and the point through which the crease must pass have rational coordinates.
The crease direction is free. Its normal vector ranges over all nonzero real pairs.
The degree is the degree of the minimal polynomial of the maximum overlap area.
-/

namespace OMA.S_mo_489200

/-- The closed rectangle with lower left corner at the origin. -/
def sheet (width height : ℚ) : Set (ℝ × ℝ) :=
  Set.Icc (0, 0) ((width : ℝ), (height : ℝ))

/-- Reflection across the line through `(px, py)` with normal vector `normal`. -/
noncomputable def reflected (px py : ℚ) (normal point : ℝ × ℝ) : ℝ × ℝ :=
  let offset :=
    2 * ((point.1 - (px : ℝ)) * normal.1 + (point.2 - (py : ℝ)) * normal.2) /
      (normal.1 ^ 2 + normal.2 ^ 2)
  (point.1 - offset * normal.1, point.2 - offset * normal.2)

/-- The intersection with the reflected rectangle is symmetric across the crease.
Half its area is the overlap of the folded flap with the stationary part. -/
noncomputable def overlap (width height px py : ℚ) (normal : ℝ × ℝ) : ℝ :=
  let R := sheet width height
  (MeasureTheory.volume (R ∩ reflected px py normal ⁻¹' R)).toReal / 2

/-- The point specifying a crease is in the interior of the rectangle. -/
def interior (width height px py : ℚ) : Prop :=
  0 < px ∧ px < width ∧ 0 < py ∧ py < height

/-- The crease with this normal maximizes the overlap among all directions. -/
def maximizes (width height px py : ℚ) (normal : ℝ × ℝ) : Prop :=
  normal ≠ 0 ∧ ∀ other : ℝ × ℝ, other ≠ 0 →
    overlap width height px py other ≤ overlap width height px py normal

theorem main :
    (∀ (width height px py : ℚ) (normal : ℝ × ℝ),
      interior width height px py → maximizes width height px py normal →
      IsAlgebraic ℚ (overlap width height px py normal) ∧
      (minpoly ℚ (overlap width height px py normal)).natDegree ≤ 6) ∧
    ∃ (width height px py : ℚ) (normal : ℝ × ℝ),
      interior width height px py ∧ maximizes width height px py normal ∧
      (minpoly ℚ (overlap width height px py normal)).natDegree = 6 := by
  sorry

end OMA.S_mo_489200
