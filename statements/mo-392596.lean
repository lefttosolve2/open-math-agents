import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# A lower bound for equal-diameter triangular dissections

Source: https://mathoverflow.net/questions/392596
Credit: Nandakumar R, for posing the question.

The bound answers Note 1 for every dissection, including dissections with
Steiner vertices and nonconforming edges. The statement counts the distinct
extreme vertices of the polygon and allows triangles to share boundary points.
-/

namespace OMA.S_mo_392596

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def hull (vertices : Finset Plane) : Set Plane := convexHull ℝ (vertices : Set Plane)

theorem main :
    ∀ (vertices : Finset Plane) (m : ℕ) (corners : Fin m → Finset Plane),
      3 ≤ vertices.card →
      (hull vertices).extremePoints ℝ = (vertices : Set Plane) →
      (∀ i, (corners i).card = 3 ∧ (interior (hull (corners i))).Nonempty) →
      hull vertices = ⋃ i, hull (corners i) →
      Pairwise (fun i j => Disjoint (interior (hull (corners i)))
                                    (interior (hull (corners j)))) →
      (∀ i j, Metric.diam (hull (corners i)) = Metric.diam (hull (corners j))) →
      vertices.card - 2 ≤ m := by sorry

end OMA.S_mo_392596
