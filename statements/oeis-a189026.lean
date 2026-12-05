import Mathlib

/-!
# A189026: primes in the short interval `(x - √x, x]` for all large `x`

Source: https://oeis.org/A189026
Credit: @Maticfu

`A189026 n` is the least `X` such that for every `x ≥ X` the half-open interval
`(x - √x, x]` contains at least `n` primes; its data begin `127, 1367, 2531, 2539, 6007, 7457,
10061, ...` and A189024 counts the primes in that interval. The entry notes that these terms exist
only if a strong form of Oppermann's conjecture (a prime between `k^2 - k` and `k^2` for `k > 1`)
holds, and that every term is prime.

Since `p ≤ x` and `p > x - √x` are equivalent to `(x - p)^2 < x`, the interval is described here
by an arithmetical condition on natural numbers, with no square roots or reals involved; `main`
then states the conjecture in the form that introduces no least `X`: for every `n ≥ 1` all
sufficiently large `x` carry at least `n` primes in `(x - √x, x]`.

The rendering was checked against the data: with this condition the least `X` for `n = 1, …, 5`
comes out as `127, 1367, 2531, 2539, 6007`, matching the entry.
-/

namespace OMA.S_oeis_a189026

/-- The number of primes in the interval `(x - √x, x]`, expressed arithmetically: the primes
`p ≤ x` with `(x - p)^2 < x`. -/
def cnt (x : ℕ) : ℕ := ((Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ (x - p) ^ 2 < x)).card

/-- A189026: for every `n ≥ 1` the interval `(x - √x, x]` contains at least `n` primes for all
sufficiently large `x` (a strong form of Oppermann's conjecture). -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ X : ℕ, ∀ x : ℕ, X ≤ x → n ≤ cnt x := by
  sorry

end OMA.S_oeis_a189026
