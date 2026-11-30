import Mathlib

/-!
# Spherical tubes in stereographic coordinates

Stéphane Laurent and Sam Nead, How to bulge out the curved edges of the stereographic tesseract?
https://mathoverflow.net/questions/455514

A tube of angular radius ε around a projected edge is the union of angular
balls about points on the edge in the unit 3-sphere. In stereographic
coordinates, each of these balls is a Euclidean ball when its closure
misses the projection pole, with the center and radius given below. The
ratio of that radius to ε tends to (1 + r²) / 2, where r is the Euclidean
distance from the projected center to the origin.
-/

open scoped Topology

namespace OMA.S_mo_455514

abbrev Point := ℝ × ℝ × ℝ

def sqNorm (x : Point) : ℝ :=
  x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2

def dot (x y : Point) : ℝ :=
  x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

-- The dot product of the inverse stereographic image of x with (v, w) on S³.
noncomputable def angularCos (x v : Point) (w : ℝ) : ℝ :=
  (2 * dot x v + w * (sqNorm x - 1)) / (sqNorm x + 1)

-- Fourth coordinate of the inverse stereographic image.
noncomputable def poleHeight (x : Point) : ℝ :=
  (sqNorm x - 1) / (sqNorm x + 1)

theorem main : (∀ (edge : Set (Point × ℝ)) (ε : ℝ), 0 < ε → ε < Real.pi →
    (∀ p ∈ edge, sqNorm p.1 + p.2 ^ 2 = 1 ∧ p.2 < Real.cos ε) →
    {x : Point | ∃ p ∈ edge, Real.cos ε < angularCos x p.1 p.2} =
    {x : Point | ∃ p ∈ edge,
      let d := Real.cos ε - p.2
      sqNorm (x - (p.1.1 / d, p.1.2.1 / d, p.1.2.2 / d)) <
        (Real.sin ε / d) ^ 2}) ∧
    (∀ x : Point, Filter.Tendsto (fun ε : ℝ =>
      (Real.sin ε / (Real.cos ε - poleHeight x)) / ε)
      (𝓝[>] 0) (𝓝 ((1 + sqNorm x) / 2))) := by
  sorry

end OMA.S_mo_455514
