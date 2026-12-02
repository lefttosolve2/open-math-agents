import Mathlib

/-!
# Doubling the cube with straightedge, compass and the quadratrix

Source: https://mathoverflow.net/questions/488066 (Feb 2025; no answers)
Credit: @sullibar

## The question, as the source states it
The Wikipedia article "Quadratrix" said (revision of 14 Nov 2024, since removed) that an
accurate construction of the quadratrix would allow the solution of two classical problems that
are impossible with compass and straightedge: doubling the cube and trisecting an angle.
Trisecting is easy with the quadratrix, but the asker could not find a way to double the cube.
N. Venner, "Algebraic Properties of Euclidean Geometry with Transcendental Curves"
(arXiv:2303.12514), only conjectures (Conjecture 60) that it is unlikely. Question: is it
possible to solve the problem of doubling the cube using straightedge, compass, and the
quadratrix?

## What this file states
Starting from the two points 0 and 1 of the complex plane (the unit segment, the edge of the
cube to be doubled), and adding at each step the intersection points of two different curves
among: lines through two constructed points, circles centred at a constructed point through
a constructed point, and the quadratrix on the unit square, one never obtains two points at
distance ∛2 (that is, whose distance cubed is 2). So the answer stated is no; a disproof
(a construction of a segment of length ∛2) answers the question just as well.

This is stronger than Venner's Conjecture 60, which is about her field T1, where the
quadratrix may only be cut by lines through the origin and horizontal lines (her Definition
35). Here it may be cut by any line and any circle, the setting of her Conjecture 69. Every T1
step is a step here, so `main` implies Conjecture 60 for ∛2, not the reverse.

Why this is not settled: the quadratrix divides any angle in any ratio and gives π
(Dinostratus), so it reaches transcendental numbers, and the algebraic-degree argument of
Wantzel no longer applies. Compass, straightedge and angle division alone cannot give ∛2
(Gleason 1988 for trisection; Venner argues it for any division), but the transcendental
points the quadratrix adds might in principle combine into ∛2. Ruling that out seems to need
transcendence results that are not known: L. Cruz and S. Koshkin (arXiv:2406.14032) leave
open even whether a restricted use of the quadratrix (horizontal and radial lines only, no
limit point) squares the circle, answering it only under Schanuel's conjecture, and note that
general lines give roots of equations like y - a tan(πy/2) = 0.

## Modelling choices
* Points are complex numbers; the given points are 0 and 1.
* Line: through two different constructed points a, b, the set {a + s (b - a) | s real}.
  Circle: centred at a constructed point c through a constructed point p (the collapsing
  compass, equivalent to the fixed compass), the sphere of radius |p - c| about c.
* The quadratrix is the one of the unit square with corners 0, 1, 1 + i, i: the curve
  x = y cot(π y / 2) of the parametric equations in the Wikipedia article "Quadratrix of
  Hippias" (the quoted "Quadratrix" revision writes y = x cot(πx/2a), the same curve with the
  axes swapped). It is taken on the whole range of y where this is defined (y not an even
  integer), as in that revision's "central portion flanked by infinite branches", together
  with the point 2/π (y = 0, where the singularity is removable; the endpoint Dinostratus used
  to square the circle, to which Sporus objected). The full curve and the limit point give the
  tool the most power: a proof of `main` also answers the reading with only the arc inside
  the square, but a disproof that needs an outer branch or 2/π answers only this reading.
* One fixed quadratrix. Quadratrices drawn on other constructed squares would add nothing
  when cut by lines and circles (a similarity with constructible data maps constructible lines
  and circles to constructible ones); only intersecting two quadratrices would be new, and it
  is not allowed.
* A step adds every point of C ∩ D for two different curves C, D. Intersecting the quadratrix
  with itself is the only excluded pair, so only lines and circles meet it.
* The constructible points form the least set containing 0 and 1 and closed under this step,
  which is the same as the points reached by finitely many steps.
* Doubling the cube: constructing two points at distance ∛2 times the unit segment.
-/

namespace OMA.S_mo_488066

/-- The quadratrix of Hippias on the unit square with corners 0, 1, 1 + i, i: the points
`t cot(π t / 2) + t i` for real `t` that is not an even integer (where `sin (π t / 2) ≠ 0`),
together with the point `2/π` that fills the removable singularity at `t = 0`. -/
def quadratrix : Set ℂ :=
  {z | z = ((2 / Real.pi : ℝ) : ℂ) ∨
    ∃ t : ℝ, Real.sin (Real.pi * t / 2) ≠ 0 ∧ z = ⟨t * Real.cot (Real.pi * t / 2), t⟩}

/-- The line through `a` and `b` (a line when `a ≠ b`). -/
def line (a b : ℂ) : Set ℂ :=
  {z | ∃ s : ℝ, z = a + (s : ℂ) * (b - a)}

/-- The curves that can be drawn once the points of `S` are known: the quadratrix, the line
through two different points of `S`, and the circle centred at a point of `S` passing through a
point of `S`. -/
def curves (S : Set ℂ) : Set (Set ℂ) :=
  {C | C = quadratrix ∨ (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ C = line a b) ∨
    ∃ c ∈ S, ∃ p ∈ S, C = Metric.sphere c (dist p c)}

/-- `S` contains every intersection point of two different curves drawn from its points. -/
def IsClosedUnderIntersections (S : Set ℂ) : Prop :=
  ∀ C ∈ curves S, ∀ D ∈ curves S, C ≠ D → C ∩ D ⊆ S

/-- The points constructible from `0` and `1` with straightedge, compass and the quadratrix:
the least set containing `0` and `1` that is closed under intersections. -/
def constructible : Set ℂ :=
  ⋂₀ {S | (0 : ℂ) ∈ S ∧ (1 : ℂ) ∈ S ∧ IsClosedUnderIntersections S}

/-- MathOverflow 488066: the cube cannot be doubled with straightedge, compass and the
quadratrix, that is, no two constructible points are at distance `∛2`. A disproof (a
construction of such a segment) is an equally valid answer. -/
theorem main :
    ¬ ∃ z ∈ constructible, ∃ w ∈ constructible, dist z w ^ 3 = 2 := by
  sorry

end OMA.S_mo_488066
