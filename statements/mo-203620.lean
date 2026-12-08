import Mathlib

/-!
# Accumulating billiard reflections on a smooth nonconvex table

This states the existence question about a trajectory that has infinitely many
reflections in finite time. [MathOverflow question 203620](https://mathoverflow.net/questions/203620)

The table is a connected, open, nonconvex subset of the Euclidean plane. A smooth
real function describes the table by its negative set and the boundary by its
regular zero level. Its gradient provides the normal in the reflection law.

The trajectory is specified by consecutive boundary hits. Each chord has positive
length and its open segment lies inside the table. The unit direction along each
chord gives the velocity after rescaling to unit speed. Summability of the chord
lengths gives a finite accumulation time. Starting within the first chord gives
the corresponding trajectory with an interior initial point.
-/

namespace OMA.S_mo_203620

open scoped ContDiff RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The unit velocity along a chord with distinct endpoints. -/
noncomputable def velocity (a b : Plane) : Plane := (dist a b)⁻¹ • (b - a)

theorem main : ∃ (table : Set Plane) (level : Plane → ℝ) (hit : ℕ → Plane),
    IsOpen table ∧ IsConnected table ∧ ¬ Convex ℝ table ∧
    ContDiff ℝ ∞ level ∧ table = {x | level x < 0} ∧
    frontier table = {x | level x = 0} ∧
    (∀ x ∈ frontier table, gradient level x ≠ 0) ∧
    (∀ i, hit i ∈ frontier table) ∧
    (∀ i, hit i ≠ hit (i + 1) ∧ openSegment ℝ (hit i) (hit (i + 1)) ⊆ table) ∧
    Summable (fun i => dist (hit i) (hit (i + 1))) ∧
    (∀ i,
      let normal := gradient level (hit (i + 1))
      let incoming := velocity (hit i) (hit (i + 1))
      velocity (hit (i + 1)) (hit (i + 2)) =
        incoming - (2 * ⟪incoming, normal⟫ / ‖normal‖ ^ 2) • normal) := by
  sorry

end OMA.S_mo_203620
