import Mathlib

/-!
# A335412: edges formed by n-secting the angles of an equilateral triangle

Source: https://oeis.org/A335412 (illustrations in https://oeis.org/A277402)
Credit: @jakobbb (restating an earlier file by @vivanpoddar)

OEIS: "a(n) is the number of edges formed by n-secting the angles of an equilateral triangle."

Construction: from each corner of an equilateral triangle draw the `n - 1` segments that cut its
60° angle into `n` equal angles, each running from the corner to the opposite side. With the three
sides, the figure consists of the `3n` segments from corner `i` at the angles `k · 60°/n`,
`k < n`, measured from the side leaving corner `i` (`k = 0` is that side). The vertices are the
points where two of these segments meet (corners, feet on the sides, interior crossings), each
counted once; no two segments overlap in more than a point.

A direct computation of this construction reproduces the DATA of both A335411 and A335412 for
`n ≤ 20`.

Conjecture (Colin Barker, Jun 08 2020; Lars Blomberg checked it for `13 < n ≤ 500`):
`a(n) = a(n-1) + a(n-2) - a(n-3) + a(n-10) - a(n-11) - a(n-12) + a(n-13)` for `n > 13`,
equivalently the rational generating function recorded in the entry.
-/

namespace OMA.S_oeis_a335412

abbrev Point := ℝ × ℝ

/-- The corners `(0,0)`, `(1,0)`, `(1/2, √3/2)`, counterclockwise. -/
noncomputable def corner : Fin 3 → Point :=
  ![(0, 0), (1, 0), (1 / 2, Real.sqrt 3 / 2)]

/-- The closed triangle. -/
def triangle : Set Point := convexHull ℝ (Set.range corner)

/-- Direction of the `k`-th line from corner `i`: the side from corner `i` to corner `i + 1`
points at angle `2πi/3`, and the interior angle at corner `i` is swept counterclockwise. -/
noncomputable def direction (n : ℕ) (r : Fin 3 × Fin n) : Point :=
  let θ := 2 * Real.pi * (r.1 : ℝ) / 3 + Real.pi * (r.2 : ℝ) / (3 * n)
  (Real.cos θ, Real.sin θ)

/-- The segment from corner `r.1` at angle index `r.2`, ending on the opposite side. -/
def cut (r : Fin 3 × Fin n) : Set Point :=
  {p | p ∈ triangle ∧ ∃ t : ℝ, 0 ≤ t ∧ p = corner r.1 + t • direction n r}

/-- Points where two different segments of the figure meet. -/
def vertices (n : ℕ) : Set Point :=
  {p | ∃ r s : Fin 3 × Fin n, r ≠ s ∧ p ∈ cut r ∧ p ∈ cut s}

/-- A335412(n): the number of edges. Each segment is cut by the vertices on it into one edge fewer
than it has vertices. -/
noncomputable def a (n : ℕ) : ℕ := ∑ r : Fin 3 × Fin n, ((vertices n ∩ cut r).ncard - 1)

theorem main : ∀ n : ℕ, 13 < n →
    (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3) + a (n - 10) - a (n - 11) - a (n - 12) +
      a (n - 13) := by
  sorry

end OMA.S_oeis_a335412
