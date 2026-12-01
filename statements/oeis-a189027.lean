import Mathlib

/-!
# A189027: primes in the longer short interval `(x - 2√x, x]`

Source: https://oeis.org/A189027
Credit: @Maticfu

`A189027 n` is the least `X` such that for every `x ≥ X` the interval `(x - 2√x, x] contains at
least `n` primes; its data begin `2, 3, 37, 139, 331, 1409, 1423, 1427, 2239, 3163, 3181, 3511,
...` and A189025 counts the primes in that interval. It is the companion of A189026 (interval
`(x - √x, x]`). The entry notes that these terms exist only if a strong form of Legendre's
conjecture (a prime between consecutive squares) holds, and that every term is prime.

Since `p ≤ x` and `p > x - 2√x` are equivalent to `(x - p)^2 < 4x`, the interval is described here
by an arithmetical condition on natural numbers; `main` states the conjecture in the form that
introduces no least `X`: for every `n ≥ 1` all sufficiently large `x` carry at least `n` primes in
`(x - 2√x, x]`.

The rendering was checked against the data: with this condition the least `X` for `n = 1, …, 5`
comes out as `2, 3, 37, 139, 331`, matching the entry.
-/

namespace OMA.S_oeis_a189027

/-- The number of primes in the interval `(x - 2√x, x]`, expressed arithmetically: the primes
`p ≤ x` with `(x - p)^2 < 4x`. -/
def cnt (x : ℕ) : ℕ := ((Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ (x - p) ^ 2 < 4 * x)).card

/-- A189027: for every `n ≥ 1` the interval `(x - 2√x, x]` contains at least `n` primes for all
sufficiently large `x` (a strong form of Legendre's conjecture). -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ X : ℕ, ∀ x : ℕ, X ≤ x → n ≤ cnt x := by
  sorry

end OMA.S_oeis_a189027
