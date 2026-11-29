import Mathlib

/-!
# OEIS A200139: unsigned A118800, and rows = unsigned diagonals of the Chebyshev triangle A028297

Source: https://oeis.org/A200139
Credit: @kristianstoyl

A200139: "Triangle T(n,k), read by rows, given by (1,1,0,0,0,0,0,0,0,...) DELTA
(1,0,0,0,0,0,0,0,0,...) where DELTA is the operator defined in A084938."
Rows: 1; 1, 1; 2, 3, 1; 4, 8, 5, 1; 8, 20, 18, 7, 1; 16, 48, 56, 32, 9, 1; ...

The two comments formalised here (Tom Copeland):
"Apparently, rows of this array are unsigned diagonals of A028297. - Tom Copeland, Oct 11 2014"
"Unsigned A118800, so my conjecture above is true. - Tom Copeland, Nov 14 2016"
(The same conjecture is recorded in A028297: "Apparently, unsigned diagonals of this array are
rows of A200139.") `main` is the conjunction of both assertions: the triangle is A118800 without
signs, and its rows are the unsigned diagonals of A028297.

Definitions (each from a formula of the corresponding entry).
* `A200139 n k`: "T(n,k) = 2*T(n-1,k)+T(n-1,k-1) with T(0,0)=T(1,0)=T(1,1)=1 and T(n,k)=0 for
  k<0 or for n<k." Checked with `#eval` against all 66 terms of the DATA section (rows 0..10).
* `A118800 n k`: "T(n,k)=2*T(n-1,k)-T(n-1,k-1) with T(0,0)=T(1,0)=1, T(1,1)=-1, T(n,k)=0 if k<0
  or if k>n." (Philippe Deléham, Nov 25 2013). Checked with `#eval` against all 66 terms of the
  DATA section of A118800 (rows 0..10).
* A028297 is "Coefficients of Chebyshev polynomials of the first kind: triangle of coefficients
  in expansion of cos(n*x) in descending powers of cos(x)": row `m` lists the nonzero
  coefficients of `T_m(x)`, so its `k`-th entry (`0 ≤ k ≤ m/2`) is the coefficient of
  `x^(m-2k)`. It is defined from Mathlib's `Polynomial.Chebyshev.T` (not computable; e.g.
  `T_4 = 8x^4 - 8x^2 + 1` gives row 4 = 8, -8, 1).

Reading of "rows are unsigned diagonals". The entries `A028297(n+k, k)`, `k = 0, 1, ..., n`, form
the diagonal of the irregular triangle A028297 that starts at the first entry of row `n`
(`A028297(n+k, k)` exists exactly when `k ≤ (n+k)/2`, i.e. `k ≤ n`), and row `n` of A200139 is
claimed to be the list of their absolute values:
`A200139(n,k) = |A028297(n+k, k)|` for `0 ≤ k ≤ n`. Example `n = 4`: 8, 20, 18, 7, 1 against
A028297 entries 8 (row 4), -20 (row 5), 18 (row 6), -7 (row 7), 1 (row 8).
For `k ≤ n` the exponent `(n+k) - 2k` is an ordinary subtraction.
-/

namespace OMA.S_oeis_a200139

/-- A200139, by the recurrence `T(n,k) = 2*T(n-1,k) + T(n-1,k-1)`,
`T(0,0) = T(1,0) = T(1,1) = 1`, `T(n,k) = 0` for `k > n`. -/
def A200139 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, _ + 2 => 0
  | n + 2, 0 => 2 * A200139 (n + 1) 0
  | n + 2, k + 1 => 2 * A200139 (n + 1) (k + 1) + A200139 (n + 1) k

/-- A118800, by the recurrence `T(n,k) = 2*T(n-1,k) - T(n-1,k-1)`,
`T(0,0) = T(1,0) = 1`, `T(1,1) = -1`, `T(n,k) = 0` for `k > n`. -/
def A118800 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | 1, 0 => 1
  | 1, 1 => -1
  | 1, _ + 2 => 0
  | n + 2, 0 => 2 * A118800 (n + 1) 0
  | n + 2, k + 1 => 2 * A118800 (n + 1) (k + 1) - A118800 (n + 1) k

/-- A028297: the `k`-th entry of row `m` is the coefficient of `x^(m-2k)` in the Chebyshev
polynomial of the first kind `T_m` (meaningful for `0 ≤ k ≤ m/2`). -/
noncomputable def A028297 (m k : ℕ) : ℤ :=
  (Polynomial.Chebyshev.T ℤ (m : ℤ)).coeff (m - 2 * k)

/-- A200139 is A118800 without signs, and its rows are the unsigned diagonals of A028297. -/
theorem main : (∀ n k : ℕ, A200139 n k = |A118800 n k|) ∧
    (∀ n k : ℕ, k ≤ n → A200139 n k = |A028297 (n + k) k|) := by
  sorry

end OMA.S_oeis_a200139
