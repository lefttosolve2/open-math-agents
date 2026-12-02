import Mathlib

/-!
# A179290: Decimal expansion of the edge of a regular icosahedron with
circumscribed sphere of radius 1.

Source: https://oeis.org/A179290
Credit: @gaudinfrederic

The entry records the conjecture that `(10/3)` times this constant equals the
volume of the conjectured maximum-volume polyhedron inscribed in a sphere of
radius 1 (60 congruent triangular faces, icosahedral symmetry).

Formalization:
* The circumradius of a regular icosahedron of edge `x` is
  `R = x·√(10 + 2√5)/4`, so for `R = 1` the edge is `c = 4/√(10 + 2√5)`
  (≈ 1.05146222423826720...).
* `a k` is the `k`-th digit of `c`, units first: `a k = ⌊10^(k-1)·c⌋ % 10`.
* Since `c² = 2 - (2/5)√5` is irrational, `⌊10^e·c⌋` is evaluated as
  `⌊√(16·10^(2e)/D)⌋` with `D = 10 + 2√5` replaced by its rational truncation
  `(10^(K+1) + 2·⌊√5·10^K⌋)/10^K` at `K = 2e + 80` guard digits; both square
  roots use integer Newton iteration `isqrtAux`. The truncation error is
  `O(10^(e-K))`, far below digit level for `e ≤ 29`.
-/

namespace OMA.S_oeis_a179290

/-- Newton iteration for the integer square root, with fuel. -/
def isqrtAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | fuel + 1, N, x =>
    if (x + N / x) / 2 < x then isqrtAux fuel N ((x + N / x) / 2) else x

/-- `⌊√5·10^K⌋` by integer Newton iteration on `5·10^(2K)`. -/
def sqrt5scaled (K : ℕ) : ℕ := isqrtAux 4000 (5 * 10 ^ (2 * K)) (5 * 10 ^ (2 * K))

/-- `a k` is the `k`-th decimal digit (units first) of
`c = 4/√(10 + 2√5)`, the edge of a regular icosahedron of circumradius 1. -/
def a (k : ℕ) : ℕ :=
  let e := k - 1
  let K := 2 * e + 80
  let s5 := sqrt5scaled K
  isqrtAux 4000 (16 * 10 ^ (2 * e) * 10 ^ K / (10 ^ (K + 1) + 2 * s5))
    (16 * 10 ^ (2 * e) * 10 ^ K) % 10

/-- The first 30 digits of A179290. -/
theorem main : (List.range 30).map (fun n => a (n + 1)) =
    [1,0,5,1,4,6,2,2,2,4,2,3,8,2,6,7,2,1,2,0,5,1,3,3,8,1,6,9,6,9] := by
  sorry

end OMA.S_oeis_a179290
