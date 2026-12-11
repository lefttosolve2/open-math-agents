import Mathlib

/-!
# A nonrectangular polygon with a uniform two-layer fold

https://mathoverflow.net/questions/365675

The isosceles triangle with vertices (-1,0), (1,0), and (0,1) folds along
its vertical altitude. Away from the crease, every point of the folded
footprint lies beneath exactly two sheet points. The footprint has half
the original area, and the triangle lacks the central symmetry of a rectangle.
-/

namespace OMA.S_mo_365675

open Set MeasureTheory

abbrev Plane := ℝ × ℝ

def sheet : Set Plane := {p | |p.1| + p.2 ≤ 1 ∧ 0 ≤ p.2}

noncomputable def fold (p : Plane) : Plane := (|p.1|, p.2)

theorem main :
    (¬ ∃ c : Plane, ∀ p ∈ sheet, c + c - p ∈ sheet) ∧
    (0 < volume sheet ∧ volume sheet < ⊤) ∧
    volume sheet = 2 * volume (fold '' sheet) ∧
    ∀ y ∈ fold '' sheet, y.1 ≠ 0 →
      ∃ p q : Plane, p ≠ q ∧
        ∀ x : Plane, (x ∈ sheet ∧ fold x = y) ↔ x = p ∨ x = q := by
  sorry

end OMA.S_mo_365675
