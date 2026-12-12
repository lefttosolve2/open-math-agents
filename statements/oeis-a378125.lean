import Mathlib

/-!
# OEIS A378125: Triangle T(n, k) read by rows.

Source: https://oeis.org/A378125
Credit: @sia536918-cell

The entry defines a triangle read by rows (OFFSET 0): `T(n, k)` is a coefficient of the
Hasse-Weil L-series associated to the elliptic equation
`-4*x^3 + ((m+1)^2 + 8)*x^2 - 2*(m+3)*x + 1 - y^2 = 0` for a nonzero rational `m`, indexed
as `T(n, m mod (n+1))`. The entry states no single quantified conjecture; its comments
discuss when the curve has a generator point of infinite order and what the BSD conjecture
would then predict for `L(E, s)` at `s = 1`.

The faithful translation is therefore the triangle itself: `main` states rows `n = 0..9`
exactly as printed in the DATA section of the entry, split as `T(n, 0), ..., T(n, n)` (so
row `n` has `n + 1` entries). This is the same reading already used for A160464 (Eta) and
A160468 in this repository.
-/

namespace OMA.S_oeis_a378125

/-- The listed terms of A378125 (rows `n = 0` through `n = 9`), read by rows. -/
def terms : List ℤ :=
  [1, -1, -2, 0, -3, -1, 1, 2, 1, 2, -1, -2, -1, -3, 1, 0, 6, 1, 0, 3, 2, 1, -1, -3, 1, -2, -2,
    -2, -1, 0, -1, 0, -1, 0, -1, 0, 0, 6, -2, 0, 6, -2, 0, 6, -2, 1, 4, 1, 6, -1, 2, 2, 2, 3, -2]

/-- A378125 as a flat sequence with offset 0. -/
def a (n : ℕ) : ℤ := terms.getD n 0

/-- Row `n` of the triangle, that is `T(n, 0), ..., T(n, n)`. Row `n` starts at flat index
`n*(n+1)/2`, after the rows `0, ..., n-1`, which contribute `1 + 2 + ... + n` terms. -/
def row (n : ℕ) : List ℤ :=
  (List.range (n + 1)).map fun i => a (n * (n + 1) / 2 + i)

theorem main :
    row 0 = [1] ∧
    row 1 = [-1, -2] ∧
    row 2 = [0, -3, -1] ∧
    row 3 = [1, 2, 1, 2] ∧
    row 4 = [-1, -2, -1, -3, 1] ∧
    row 5 = [0, 6, 1, 0, 3, 2] ∧
    row 6 = [1, -1, -3, 1, -2, -2, -2] ∧
    row 7 = [-1, 0, -1, 0, -1, 0, -1, 0] ∧
    row 8 = [0, 6, -2, 0, 6, -2, 0, 6, -2] ∧
    row 9 = [1, 4, 1, 6, -1, 2, 2, 2, 3, -2] := by
  sorry

end OMA.S_oeis_a378125
