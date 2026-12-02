import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Isometry

/-! [Left to Solve](https://lefttosolve.com/p/oeis-a379732) · [OEIS A379732](https://oeis.org/A379732)
· [Jiao and Torquato](https://arxiv.org/abs/1107.2300)

The conjectured maximum packing fraction of regular truncated tetrahedra, with
arbitrary congruent copies and disjoint interiors. -/

namespace OMA.S_oeis_a379732

abbrev Space := EuclideanSpace ℝ (Fin 3)

def tetraVertex (i : Fin 4) : Space :=
  WithLp.toLp 2 (![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] i)

/-- Cut each original tetrahedral edge one third of the way from each end. -/
def truncatedTetrahedron : Set Space :=
  convexHull ℝ { x | ∃ i j : Fin 4, i ≠ j ∧
    x = (2 / 3 : ℝ) • tetraVertex i + (1 / 3 : ℝ) • tetraVertex j }

def isPacking (pieces : Set (Set Space)) : Prop :=
  (∀ S ∈ pieces, ∃ e : Space ≃ᵢ Space, S = e '' truncatedTetrahedron) ∧
  (∀ S ∈ pieces, ∀ T ∈ pieces, S ≠ T → Disjoint (interior S) (interior T))

noncomputable def fractionInCube (pieces : Set (Set Space)) (n : ℕ) : ℝ :=
  let cube : Set Space := { x | ∀ i : Fin 3, |x i| ≤ (n : ℝ) }
  (MeasureTheory.volume (⋃₀ pieces ∩ cube)).toReal / (2 * (n : ℝ))^3

noncomputable def packingFraction (pieces : Set (Set Space)) : ℝ :=
  Filter.limsup (fractionInCube pieces) Filter.atTop

theorem main :
    IsGreatest { d : ℝ | ∃ pieces : Set (Set Space), isPacking pieces ∧ packingFraction pieces = d }
      (207 / 208) := by
  sorry

end OMA.S_oeis_a379732
