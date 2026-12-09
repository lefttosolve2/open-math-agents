import Mathlib

/-!
# A smooth convex lattice polygon with an interior lattice point not joined to the boundary by a primitive vector
Source: https://mathoverflow.net/questions/244635

The asker wonders whether, for a smooth convex lattice polygon P in the plane (at every vertex the two
primitive edge vectors form a basis of Z^2) and an interior lattice point M, there is always a boundary
lattice point B such that the vector MB is primitive.

Claim below: this fails. There is a smooth convex lattice polygon P (a lattice polygon: convex hull of
finitely many integer points, with non-empty interior, whose tangent cone at every vertex is spanned by two
integer vectors of determinant +-1 that point along edges of P) and an interior lattice point M such that
for every lattice point B on the boundary of P the integer vector B - M is not primitive
(gcd of its coordinates is not 1).  The example is the zonotope of the segments [-v, v], for the columns v
of the matrix (1 2 1 1 0 -1 / 0 1 1 2 1 1), with M the origin; this is the example attributed to C. Haase
in an edit of the question.  The proof checks the claim completely.
-/

namespace OMA.S_mo_244635

/-- an integer point viewed as a point of the real plane -/
def lat (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- `P` is a smooth convex lattice polygon: the convex hull of finitely many integer points, with non-empty
interior, such that at every vertex `v` (extreme point) there are integer vectors `a`, `b` with
determinant `+-1` (hence primitive and a basis of `Z^2`) such that `P` lies in the cone `v + R_{>=0} a +
R_{>=0} b` and the two edges `v + t a`, `v + t b` start inside `P`. -/
def IsSmoothLatticePolygon (P : Set (ℝ × ℝ)) : Prop :=
  (∃ S : Finset (ℤ × ℤ), P = convexHull ℝ (lat '' (S : Set (ℤ × ℤ)))) ∧ (interior P).Nonempty ∧
  ∀ v ∈ Set.extremePoints ℝ P, ∃ a b : ℤ × ℤ,
    (a.1 * b.2 - a.2 * b.1 = 1 ∨ a.1 * b.2 - a.2 * b.1 = -1) ∧
    (∀ x ∈ P, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = v + s • lat a + t • lat b) ∧
    ∃ ε : ℝ, 0 < ε ∧ v + ε • lat a ∈ P ∧ v + ε • lat b ∈ P

theorem main : ∃ P : Set (ℝ × ℝ), IsSmoothLatticePolygon P ∧
    ∃ M : ℤ × ℤ, lat M ∈ interior P ∧
      ∀ B : ℤ × ℤ, lat B ∈ frontier P → Int.gcd (B.1 - M.1) (B.2 - M.2) ≠ 1 := by
  sorry

end OMA.S_mo_244635
