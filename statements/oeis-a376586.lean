import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Fib.Basic

/-!
# A376586: the first column of the triangle is the Fibonacci numbers

Source: https://oeis.org/A376586
Credit: @rickyrobinett

OEIS A376586 (offset 0): irregular triangle `T(n, k)`, `n ≥ 0`, `k ≥ 0`, read by rows with row
polynomials `P(n-1, n-1)` for `n > 0` with `T(0, 0) = 1`, where
`P(n, k) = (-1)^(n-k) * z^f(n-k+1) * P(n, k-1) + P(k-1, k-1)` for `0 < k ≤ n`, with `P(n, k) = 0`
for `k > n`, `P(n, 0) = 1` for `n ≥ 0`, and where `f(2n+1) = n`, `f(2n) = 2n` for `n ≥ 0`.

The entry records (FORMULA, Conjectures): `T(n, 0) = A000045(n+1)` for `n ≥ 0`, where A000045 is
the Fibonacci sequence `F(0) = 0`, `F(1) = 1` (`Nat.fib`).

`T n k` is the coefficient of `z^k` in the `n`-th row polynomial (row `0` is the constant
polynomial `1`, row `n > 0` is `P(n-1, n-1)`), so `T n 0` is its constant coefficient.
-/

namespace OMA.S_oeis_a376586

open Polynomial

/-- The exponent function of A376586: `f(2m) = 2m`, `f(2m+1) = m`. -/
def f (m : ℕ) : ℕ := if m % 2 = 0 then m else m / 2

/-- The polynomials `P(n, k)` in `ℤ[z]`: `P(n, 0) = 1`, `P(n, k) = 0` for `k > n`, and
`P(n, k) = (-1)^(n-k) * z^f(n-k+1) * P(n, k-1) + P(k-1, k-1)` for `0 < k ≤ n`. -/
noncomputable def P (n k : ℕ) : ℤ[X] :=
  if k = 0 then 1
  else if k ≤ n then
    (-1 : ℤ[X]) ^ (n - k) * X ^ f (n - k + 1) * P n (k - 1) + P (k - 1) (k - 1)
  else 0
termination_by (n, k)

/-- The row polynomials of A376586: row `0` is `1` and row `n > 0` is `P(n-1, n-1)`. -/
noncomputable def row : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => P n n

/-- OEIS A376586: `T(n, k)` is the coefficient of `z^k` in the `n`-th row polynomial. -/
noncomputable def T (n k : ℕ) : ℤ := (row n).coeff k

/-- OEIS A376586 conjecture: `T(n, 0) = A000045(n+1)` for all `n ≥ 0`. -/
theorem main : ∀ n : ℕ, T n 0 = (Nat.fib (n + 1) : ℤ) := by
  sorry

end OMA.S_oeis_a376586
