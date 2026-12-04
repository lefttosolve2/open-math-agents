import Mathlib

/-!
# A355760: Lattice points on the outer boundary of an Archimedean spiral

Source: https://oeis.org/A355760
Credit: @bufoproover

The spiral starts at (0, 0) and makes one counterclockwise turn per unit
increase in radius, reaching (n, 0) after n turns. For each integer n ≥ 1,
the outer boundary is the image of the final turn, with radius in the closed
interval [n - 1, n], together with the closed segment from (n - 1, 0) to (n, 0).

The conjecture is that only lattice points on the positive x-axis occur on
this boundary, apart from the known starting point (0, 0), which is on the
first turn. A lattice point has two integer coordinates, and a hit means
exact coincidence. The positive x-axis consists of points with y = 0 and x > 0.
-/

namespace OMA.S_oeis_a355760

noncomputable def spiral (r : ℝ) : ℝ × ℝ :=
  (r * Real.cos (2 * Real.pi * r), r * Real.sin (2 * Real.pi * r))

noncomputable def outerBoundary (n : ℕ) : Set (ℝ × ℝ) :=
  Set.image spiral (Set.Icc ((n : ℝ) - 1) (n : ℝ)) ∪
    segment ℝ ((n : ℝ) - 1, (0 : ℝ)) ((n : ℝ), (0 : ℝ))

theorem main :
    ∀ n : ℕ, 0 < n → ∀ x y : ℤ,
      (x, y) ≠ (0, 0) →
      ((x : ℝ), (y : ℝ)) ∈ outerBoundary n →
      y = 0 ∧ 0 < x := by
  sorry

end OMA.S_oeis_a355760
