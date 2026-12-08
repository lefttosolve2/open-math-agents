import Mathlib

/-!
# A256060: Queen Dido's puzzle (the founding of Carthage): a(n) is twice the maximal area of a polygon with 1) vertices on integral Cartesian coordinates, 2) no two edges parallel, and 3) all edge lengths less than or equal to n^2.

Source: https://oeis.org/A256060
Credit: @SirMacke

The entry lists a(0..16) = 0, 0, 1, 1, 2, 36, 36, 36, 50, 53, 153, 153, 153, 333, 333, 333, 360
and comments: 'Are these values known to be optimal or are they conjectures? - N. J. A. Sloane'
and 'These values have not been proved to be optimal.'  The conjecture stated here is that every
listed value is optimal, i.e. is twice the maximal area.

Conventions (reading of the source):
* The name says 'all edge lengths less than or equal to n^2', but every example of the entry
  (a(2) = 1 from the triangle with edge vectors (1,0), (0,1), (-1,-1); a(4) = 2 from a triangle
  with edge vectors (2,0), (-1,1), (-1,-1); a(5) = 36 from an octagon with edges such as (2,1)),
  and the comment 'The sequence may increase when n is the sum of two squares', show that the
  intended condition is: the SQUARE of every edge length is at most n.  That reading is used.
* A polygon is a simple closed lattice polygon with at least 3 vertices, given by its cyclic
  list of vertices `v : Fin (m + 3) → ℤ × ℤ`; edge `i` joins `v i` to `v (i + 1)` (indices mod
  `m + 3`).  Simple means that two edges that are not cyclically adjacent are disjoint (adjacent
  edges are not parallel, so they meet only in their common vertex).
* 'No two edges parallel': the edge vectors of two distinct edges have nonzero cross product
  (antiparallel edges are excluded too, as in the entry, where the unit square is not allowed).
* Twice the area of a simple polygon is the absolute value of the shoelace sum.
* a(0) = a(1) = 0 because no such polygon exists; the maximum is taken over the set of doubled
  areas together with 0.
-/

namespace OMA.S_oeis_a256060

/-- Cross product (determinant) of two integer vectors. -/
def cross (a b : ℤ × ℤ) : ℤ := a.1 * b.2 - a.2 * b.1

/-- The `i`-th edge vector of the closed polygon with vertices `v`. -/
def edge {m : ℕ} (v : Fin (m + 3) → ℤ × ℤ) (i : Fin (m + 3)) : ℤ × ℤ := v (i + 1) - v i

/-- The `i`-th edge of the closed polygon with vertices `v`, as a segment in the real plane. -/
def side {m : ℕ} (v : Fin (m + 3) → ℤ × ℤ) (i : Fin (m + 3)) : Set (ℝ × ℝ) :=
  segment ℝ (((v i).1 : ℝ), ((v i).2 : ℝ)) (((v (i + 1)).1 : ℝ), ((v (i + 1)).2 : ℝ))

/-- `v` is a simple lattice polygon, no two of whose edges are parallel, all of whose edges have
squared length at most `n`. -/
def IsDidoPolygon (n : ℕ) {m : ℕ} (v : Fin (m + 3) → ℤ × ℤ) : Prop :=
  (∀ i, (edge v i).1 ^ 2 + (edge v i).2 ^ 2 ≤ (n : ℤ)) ∧
  (∀ i j, i ≠ j → cross (edge v i) (edge v j) ≠ 0) ∧
  (∀ i j, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → Disjoint (side v i) (side v j))

/-- Twice the area of the polygon with vertices `v` (shoelace formula). -/
def twiceArea {m : ℕ} (v : Fin (m + 3) → ℤ × ℤ) : ℕ :=
  (∑ i, cross (v i) (v (i + 1))).natAbs

/-- The terms a(0), ..., a(16) listed in the OEIS entry. -/
def a : Fin 17 → ℕ :=
  ![0, 0, 1, 1, 2, 36, 36, 36, 50, 53, 153, 153, 153, 333, 333, 333, 360]

theorem main : ∀ n : Fin 17,
    IsGreatest
      (insert 0 {A : ℕ | ∃ (m : ℕ) (v : Fin (m + 3) → ℤ × ℤ),
        IsDidoPolygon (n : ℕ) v ∧ twiceArea v = A})
      (a n) := by
  sorry

end OMA.S_oeis_a256060
