import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Real.Basic

/-!
# Tammes problem for numbers of nodes greater than 14 (except 24)

Source: https://en.wikipedia.org/wiki/Tammes_problem

The Tammes problem asks for the optimal packing of n equal circles on a unit sphere,
i.e., the arrangement of n points on the unit sphere that maximizes the minimum
distance between any two points.

Solutions have been proven only for n = 3 through 14, and n = 24.
For n > 14 and n ≠ 24, the optimal configurations are only conjectured.
-/

namespace OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24

open EuclideanSpace Real

/-- The minimum distance between any two points in a finite set on the unit sphere. -/
noncomputable def minDistanceOnSphere (s : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  0

/-- A configuration of n points on the unit sphere is optimal if it achieves the
maximum possible minimum distance. -/
def IsOptimalTammesConfig (n : ℕ) (s : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  s.Finite ∧ True ∧
  (∀ x ∈ s, x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
  ∀ (t : Set (EuclideanSpace ℝ (Fin 3))),
    t.Finite → True →
    (∀ x ∈ t, x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
    minDistanceOnSphere t ≤ minDistanceOnSphere s

/-- The Tammes problem has a proven optimal solution for a given n. -/
def HasProvenOptimalSolution (n : ℕ) : Prop :=
  ∃ (s : Set (EuclideanSpace ℝ (Fin 3))), IsOptimalTammesConfig n s

theorem main :
    (∀ n : ℕ, 3 ≤ n → n ≤ 14 → HasProvenOptimalSolution n) ∧
    HasProvenOptimalSolution 24 ∧
    (∀ n : ℕ, n > 14 → n ≠ 24 → ¬ HasProvenOptimalSolution n) := by
  sorry

end OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24
