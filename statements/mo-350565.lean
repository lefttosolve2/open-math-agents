import Mathlib
/-!
# Relate the solid angle and surface measure of a surface
https://mathoverflow.net/questions/350565

We test (2) at the origin on the embedded surface consisting of two parallel planes.
Their affine sheet coordinates are `q ↦ h • (q₁,q₂,1)`, for `h = 1,2`.
These give a single global chart by placing the two parameter planes in disjoint open
half-planes (e.g. using `±exp` on the first coordinate). In the affine coordinates
the surface element is `h² dq`, the upward normal has dot product `1 / length1 q`
with the unit direction, and distance from the origin is `h * length1 q`.
The statement is the proposed equality for all bounded Borel subsets of this surface,
written in those coordinates. Surface area on the unit sphere is Hausdorff 2-measure.
-/
namespace OMA.S_mo_350565
open MeasureTheory Set
abbrev P := ℝ × ℝ
abbrev E := EuclideanSpace ℝ (Fin 3)
def point (h : ℝ) (q : P) : E := h • WithLp.toLp 2 ![q.1, q.2, (1:ℝ)]
noncomputable def radial (x : E) : E := ‖x‖⁻¹ • x
noncomputable def length1 (q : P) : ℝ := Real.sqrt (q.1^2 + q.2^2 + 1)
noncomputable def density (h : ℝ) (q : P) : ℝ := h^2 * (1 / length1 q) / (h * length1 q)^2

theorem main : ∀ A B : Set P, MeasurableSet A → MeasurableSet B → Bornology.IsBounded A → Bornology.IsBounded B →
  ((Measure.hausdorffMeasure 2) (radial '' ((point 1 '' A) ∪ (point 2 '' B)))).toReal =
  (∫ q in A, density 1 q) + (∫ q in B, density 2 q) := by sorry
end OMA.S_mo_350565
