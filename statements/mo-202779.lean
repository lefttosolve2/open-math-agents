import Mathlib

/-!
# Dividing a convex region to minimize average distances

Source: https://mathoverflow.net/questions/202779
-/

namespace OMA.S_mo_202779

open MeasureTheory
open scoped BigOperators ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A Lebesgue-measurable partition of the region into indexed cells of area `1 / n`. -/
structure EqualAreaPartition (C : Set Plane) (n : ℕ) where
  cell : Fin n → Set Plane
  measurable_cell : ∀ i, NullMeasurableSet (cell i) volume
  disjoint_cells : Pairwise (fun i j => Disjoint (cell i) (cell j))
  union_cells : (⋃ i, cell i) = C
  area_cell : ∀ i, volume (cell i) = 1 / (n : ℝ≥0∞)

/-- The total cost obtained by integrating the indicated power of the Euclidean distance
to the assigned site over each cell. -/
noncomputable def cost {C : Set Plane} {n : ℕ} (power : ℕ) (p : Fin n → Plane)
    (P : EqualAreaPartition C n) : ℝ :=
  ∑ i, ∫ x in P.cell i, dist x (p i) ^ power

/-- Does each objective admit a uniform additive bound for the excess cost of using a
minimizer of the other objective? The bounds range over all site counts, regions, and site
placements, and apply to every choice of the two minimizing partitions. -/
theorem main :
    ∃ B₁ B₂ : ℝ,
      ∀ (n : ℕ), 0 < n →
      ∀ (C : Set Plane), Convex ℝ C → volume C = 1 →
      ∀ (p : Fin n → Plane), Function.Injective p → (∀ i, p i ∈ C) →
      ∀ (P₁ P₂ : EqualAreaPartition C n),
        (∀ P : EqualAreaPartition C n, cost 1 p P₁ ≤ cost 1 p P) →
        (∀ P : EqualAreaPartition C n, cost 2 p P₂ ≤ cost 2 p P) →
        cost 1 p P₂ - cost 1 p P₁ ≤ B₁ ∧ cost 2 p P₁ - cost 2 p P₂ ≤ B₂ := by
  sorry

end OMA.S_mo_202779
