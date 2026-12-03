import Mathlib

/-!
# A two-dimensional image with many separated functions

Source: https://mathoverflow.net/questions/392762

There is no estimate with exponent min(p,q) and prefactor controlled just
by the dimensions. Fix p=4 and q=2. For each side length m≥2 our image
is the suspension of a polygon with m³ vertices. Its equator in function
space consists of the segments between consecutive coordinate unit vectors
(cyclic order). Nonadjacent segments are disjoint, so the equator is a
polygonal circle. At height v in [0,1], shrink that circle by min(v,1-v).
Only the two end circles collapse to points. This gives the usual
piecewise-linear two-sphere, embedded in a finite-dimensional supremum
norm function space. Equivalently, matching corresponding triangles to the
two cones over a regular planar polygon gives a piecewise affine
homeomorphism to the boundary of an ordinary bipyramid.

The parameter cube below has side one: divide the four original parameters
by 2π. The first three use their supremum distance, bounded by their sum
of absolute differences. Thus the displayed estimate gives the requested
Lipschitz estimate for the original ℓ¹ norm. The Lipschitz constant is O(m),
yet at the fixed covering radius 1/5 every net needs at least m³ centers.
Even a prefactor depending on p and q cannot repair the proposed bound.
A finite atlas of Lipschitz charts of bounded extent *does* give a bound
with exponent q and a constant depending on those charts, for example
for each fixed compact smoothly embedded manifold. Dimension alone
does not bound that constant.
-/
namespace OMA.S_mo_392762
open Set

abbrev Position := Fin 3 → ℝ
abbrev Values (m : ℕ) := Option (Fin (m^3)) → ℝ

def point {m : ℕ} (i : Fin (m^3)) (v t : ℝ) : Values m
  | none => v
  | some j => min v (1-v) * (if j = i then 1-t else if j = finRotate _ i then t else 0)

def surface (m : ℕ) : Set (Values m) :=
  {y | ∃ i v t, v ∈ Icc (0:ℝ) 1 ∧ t ∈ Icc (0:ℝ) 1 ∧ y = point i v t}

def domain (x : Position) (t : ℝ) : Prop :=
  (∀ j, x j ∈ Ico (0:ℝ) 1) ∧ t ∈ Ico (0:ℝ) 1

/-- A uniformly controlled four-parameter surjection onto each polygonal
sphere, and a lower bound on its covering number (even for external centers). -/
theorem main : ∀ m : ℕ, 2 ≤ m →
    (∃ F : Position → ℝ → Values m,
      (∀ y, y ∈ surface m ↔ ∃ x t, domain x t ∧ F x t = y) ∧
      ∀ x t x' t', domain x t → domain x' t' →
        dist (F x t) (F x' t') ≤ (4*((m:ℝ)+1)+2) * (dist x x' + |t-t'|)) ∧
    ∀ U : Finset (Values m),
      (∀ y ∈ surface m, ∃ z ∈ U, dist y z ≤ 1/5) → m^3 ≤ U.card := by
  sorry
end OMA.S_mo_392762
