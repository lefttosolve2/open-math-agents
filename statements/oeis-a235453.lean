import Mathlib

/-!
# A235453: Triangle T(n, k) = Number of non-equivalent (mod D_4) ways to arrange k indistinguishable points on an n X n square grid so that no three of them are collinear. Triangle read by rows.

Source: https://oeis.org/A235453
Credit: @moopmopper

Comment in the entry: 2n is an upper bound on the number of points that can be placed on the
grid. For large n, it is conjectured that this bound is not reached (see MathWorld link).

Conventions:
* The `n × n` grid is the set of integer points `(x, y)` with `0 ≤ x < n` and `0 ≤ y < n`.
* Three points are collinear if they lie on one line of the plane, in any direction (not only
  rows, columns and diagonals); for integer points `p, q, r` this is the vanishing of the cross
  product of `q - p` and `r - p`, computed in `ℤ`. "No three of them are collinear" means that no
  three pairwise distinct points of the set are collinear.
* The bound `2n` holds because each of the `n` rows of the grid contains at most two of the
  points. The bound is reached for a given `n` iff `T(n, 2n) > 0`, iff some set of `2n` grid
  points has no three collinear points: counting only up to the 8 symmetries of the square (D_4)
  does not affect whether such a set exists. As a subset of such a set is again one, this is the
  same as asking for a set of at least `2n` points.
* "For large n, this bound is not reached" is read as: there is `N` such that for every `n ≥ N`,
  every set of points of the `n × n` grid with no three collinear has fewer than `2n` points
  (equivalently, `T(n, 2n) = 0` for all `n ≥ N`).
* Sanity check: with these definitions, a direct enumeration up to the 8 symmetries of the
  square reproduces rows `n = 1, ..., 5` of the entry (row 5: 6, 49, 290, 1253, 3192, 4699, 3385,
  1076, 110, 5); in particular `2n`-point sets exist for `2 ≤ n ≤ 5`, so the restriction to
  large `n` cannot be dropped.
-/

namespace OMA.S_oeis_a235453

/-- `p` is a point of the `n × n` grid: an integer point `(x, y)` with `0 ≤ x < n`, `0 ≤ y < n`. -/
def InGrid (n : ℕ) (p : ℤ × ℤ) : Prop :=
  0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n

/-- Three integer points lie on one line: the cross product of `q - p` and `r - p` vanishes. -/
def Collinear3 (p q r : ℤ × ℤ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

/-- No three pairwise distinct points of `S` are collinear. -/
def NoThreeInLine (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear3 p q r

/-- For all large `n`, the bound `2n` is not reached: every no-three-in-line set of points of the
`n × n` grid has fewer than `2n` points. -/
theorem main : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset (ℤ × ℤ), (∀ p ∈ S, InGrid n p) → NoThreeInLine S → S.card < 2 * n := by
  sorry

end OMA.S_oeis_a235453
