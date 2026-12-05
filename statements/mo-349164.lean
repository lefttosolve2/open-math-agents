import Mathlib

/-!
# Metric projection onto a flat through the tip of a CAT(0) tangent cone

Source: https://mathoverflow.net/questions/349164

Let o be the tip, i a flat with i(0)=o, and i(p) the closest point of
the flat to v. The question asks how the metric pairing of i(h) with v
changes when v is projected to the flat. It can only increase. More
precisely, twice the increase equals
d(v,i(h))² - d(v,i(p))² - ‖h-p‖².
Thus the pairing is preserved exactly when the Pythagorean inequality for
these three points is an equality. In the opposite direction -h one gets
the other bound on the ordinary inner product of h and p.

The source supplies existence of the nearest point and the CAT(0)
property of the tangent cone. CATComparison is the usual squared-distance
comparison on segments with parameter t. ConeLaw is the metric cone
distance formula written with chordal distance on the unit sphere:
for radii r,s and unit directions a,b, the squared distance is
(r-s)² + rs d(a,b)². This follows from the defining cosine formula and
d(a,b)² = 2 - 2 cos(angle(a,b)). The map u sends a nonzero point to
its unit direction; its value at o does not affect the formula. The
proof derives homogeneity, the Pythagorean inequality, and equality
for the triangle formed by v, its projection, and the cone tip.

For a strict example glue a half-line to a Euclidean plane at the origin.
The resulting space is complete, separable and CAT(0) by the basic gluing
theorem (Bridson and Haefliger, Metric Spaces of Non-Positive Curvature,
II.11.1), and is itself its tangent cone at the origin: the new unit
direction makes angle π with each planar direction. Wedge realizes this
path metric as the corresponding subset of the ℓ¹ product. The machine
proof computes the nearest point and both pairings for the unit point on
the ray, obtaining -‖h‖ and 0. The gluing theorem itself is cited here.
-/

noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace OMA.S_mo_349164

section
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]

def pairing {X : Type*} [MetricSpace X] (o x y : X) : ℝ :=
  (dist x o ^ 2 + dist y o ^ 2 - dist x y ^ 2)/2

def ConeLaw {X : Type*} [MetricSpace X] (o : X) (u : X → X) : Prop :=
  ∀ x y, dist x y ^ 2 = (dist x o - dist y o)^2 +
    dist x o * dist y o * dist (u x) (u y)^2

def CATComparison (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b m z : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    dist a m = t * dist a b → dist m b = (1-t) * dist a b →
    dist z m ^ 2 ≤ (1-t) * dist z a ^ 2 + t * dist z b ^ 2 - t*(1-t)*dist a b ^ 2
end

section
abbrev Wedge (E : Type*) [NormedAddCommGroup E] :=
  {x : WithLp 1 (E × ℝ) // x.snd = 0 ∨ (x.fst = 0 ∧ 0 ≤ x.snd)}

def plane {E : Type*} [NormedAddCommGroup E] (h : E) : Wedge E :=
  ⟨WithLp.toLp 1 (h,0), Or.inl rfl⟩

def rayPoint (E : Type*) [NormedAddCommGroup E] : Wedge E :=
  ⟨WithLp.toLp 1 (0,1), Or.inr ⟨rfl,zero_le_one⟩⟩
end

theorem main : ∀ (E X : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]
    (i : E → X) (_ : Isometry i) (u : X → X) (_ : ConeLaw (i 0) u)
    (_ : CATComparison X) (v : X) (p : E) (_ : ∀ h, dist v (i p) ≤ dist v (i h)),
    (dist v (i 0)^2 = dist v (i p)^2 + ‖p‖^2) ∧
    (∀ h : E, pairing (i 0) (i h) (i p) = inner ℝ h p ∧
      pairing (i 0) (i h) v ≤ inner ℝ h p ∧ inner ℝ h p ≤ -pairing (i 0) (i (-h)) v ∧
      2*(pairing (i 0) (i h) (i p)-pairing (i 0) (i h) v) =
        dist v (i h)^2-(dist v (i p)^2+‖h-p‖^2)) ∧
    (Isometry (@plane E _) ∧
      (∀ h : E, dist (rayPoint E) (plane 0) ≤ dist (rayPoint E) (plane h)) ∧
      ∀ h : E, pairing (plane 0) (plane h) (rayPoint E) = -‖h‖ ∧
        pairing (plane 0) (plane h) (plane 0) = 0) := by
  sorry

end OMA.S_mo_349164
