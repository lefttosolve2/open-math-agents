import Mathlib

/-!
# OEIS A160474: The Zeta triangle.

Source: https://oeis.org/A160474
Credit: @sia536918-cell

The entry introduces the Zeta triangle `ZETA(n, m)` of coefficients of the Zeta polynomials,
indexed by `n = 2, 3, ...` and `m = 1, ..., n - 1` (OFFSET 2,2), and gives its rows. The
EXAMPLE section prints

  [-1],
  [51, -10],
  [-10594, 2961, -210],
  [356487, -115940, 12642, -420],

and the DATA section continues the triangle up to `n = 7`; those 21 terms, read by rows, are
`terms` below, and `row n` is the `n`-th row of the triangle.

The entry ends with the sentence

  Some of our results are conjectures based on numerical evidence.

This is a caveat about the source paper rather than a single quantified assertion, so the
faithful translation of this entry is the triangle itself: `main` states the six rows the
entry lists, exactly as printed in its EXAMPLE and DATA sections. This is the same reading
already used for the sibling triangles A160464 (Eta) and A160487 (Lambda) in this repository.
The documented relation between the entries of consecutive rows,
`ZETA(n,m) = ZL(n) * (ZETA(n-1,m-1) - (n-1)^2 * ZETA(n-1,m))`, is not restated here: `ZL(n)`
is the separate sequence A160479, which already has its own statement in this repository.
-/

namespace OMA.S_oeis_a160474

/-- The listed terms of A160474 (rows `n = 2` through `n = 7`), read by rows. -/
def terms : List ℤ :=
  [-1, 51, -10, -10594, 2961, -210, 356487, -115940, 12642, -420, -101141295, 35804857,
    -4751890, 254562, -4620, 48350824787, -18071509911, 2689347661, -180909586, 5471466,
    -60060]

/-- The sequence A160474 with offset 2. -/
def a (n : ℕ) : ℤ := terms.getD (n - 2) 0

/-- Row `n` of the Zeta triangle, that is `ZETA(n, 1), ..., ZETA(n, n - 1)`. Row `n` starts
after the `(n-1)*(n-2)/2` terms contributed by the rows `2, ..., n-1`. -/
def row (n : ℕ) : List ℤ :=
  (List.range (n - 1)).map fun i => a ((n - 1) * (n - 2) / 2 + i + 2)

theorem main :
    row 2 = [-1] ∧
    row 3 = [51, -10] ∧
    row 4 = [-10594, 2961, -210] ∧
    row 5 = [356487, -115940, 12642, -420] ∧
    row 6 = [-101141295, 35804857, -4751890, 254562, -4620] ∧
    row 7 = [48350824787, -18071509911, 2689347661, -180909586, 5471466, -60060] := by
  sorry

end OMA.S_oeis_a160474
