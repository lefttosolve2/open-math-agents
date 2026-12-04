import Mathlib

/-!
# OEIS A160480: The Beta triangle read by rows.

Source: https://oeis.org/A160480
Credit: @sia536918-cell

The entry introduces the Beta triangle `BETA(n, m)` of coefficients of the Beta polynomials,
indexed by `n = 2, 3, ...` and `m = 1, ..., n - 1` (OFFSET 2,2), and gives its rows. The
EXAMPLE section prints

  [-1],
  [-11, 1],
  [-299, 36, -1],
  [-15371, 2063, -85, 1]

(the third row of the source omits a comma between 2063 and -85), and the DATA section
continues the triangle up to `n = 8`; those 28 terms, read by rows, are `terms` below, and
`row n` is the `n`-th row of the triangle.

The entry ends with the sentence

  Some of our results are conjectures based on numerical evidence, see especially A160481.

This is a caveat about the source paper rather than a single quantified assertion, so the
faithful translation of this entry is the triangle itself: `main` states the seven rows the
entry lists, exactly as printed in its EXAMPLE and DATA sections. This is the same reading
used for the sibling triangles A160464 (Eta), A160474 (Zeta) and A160487 (Lambda) in this
repository.
-/

namespace OMA.S_oeis_a160480

/-- The listed terms of A160480 (rows `n = 2` through `n = 8`), read by rows. -/
def terms : List ℤ :=
  [-1, -11, 1, -299, 36, -1, -15371, 2063, -85, 1, -1285371, 182474, -8948, 166, -1,
    -159158691, 23364725, -1265182, 29034, -287, 1, -27376820379, 4107797216, -237180483,
    6171928, -77537, 456, -1]

/-- The sequence A160480 with offset 2. -/
def a (n : ℕ) : ℤ := terms.getD (n - 2) 0

/-- Row `n` of the Beta triangle, that is `BETA(n, 1), ..., BETA(n, n - 1)`. Row `n` starts
after the `(n-1)*(n-2)/2` terms contributed by the rows `2, ..., n-1`. -/
def row (n : ℕ) : List ℤ :=
  (List.range (n - 1)).map fun i => a ((n - 1) * (n - 2) / 2 + i + 2)

theorem main :
    row 2 = [-1] ∧
    row 3 = [-11, 1] ∧
    row 4 = [-299, 36, -1] ∧
    row 5 = [-15371, 2063, -85, 1] ∧
    row 6 = [-1285371, 182474, -8948, 166, -1] ∧
    row 7 = [-159158691, 23364725, -1265182, 29034, -287, 1] ∧
    row 8 = [-27376820379, 4107797216, -237180483, 6171928, -77537, 456, -1] := by
  sorry

end OMA.S_oeis_a160480
