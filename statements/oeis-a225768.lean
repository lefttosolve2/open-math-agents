import Mathlib

/-!
# A225768: primes of the form `k^6 + n`

Source: https://oeis.org/A225768
Credit: @Maticfu

`A225768 n` is the least `k > 0` such that `k^6 + n` is prime, or `0` if `k^6 + n` is never prime.
Its data begin `0, 1, 1, 2, 1, 18, 1, 2, 0, 2, 1, 54, 1, 28, 3, 2, 1, 18, 1, 2, 399, 26, 1, 6, ...`
(indices from `0`).

The entry notes (T. D. Noe) that for `n = g^3` with `g > 1` one has
`k^6 + g^3 = (k^2 + g) (k^4 - k^2 g + g^2)` with both factors `> 1`, so no such `n` gives a prime;
`n = 1` does, namely `1^6 + 1 = 2`. The entry also records (R. Israel) that Bunyakovsky's
conjecture implies that `k^6 + n` is prime for some `k` whenever `x^6 + n` is irreducible, i.e. for
every `n` that is not a cube. `main` states exactly that, in the form that no sequence of least `k`
is introduced: for every `n ≥ 1` which is not a cube `g^3` with `g ≥ 2` there is a `k ≥ 1` with
`k^6 + n` prime.

The rendering was checked against the data: the least such `k` computed for `n < 30` reproduces the
entry exactly at every `n` that is not one of `0, 8, 27`, and those three are precisely the
nonpositive numbers and the cubes `g^3` with `g ≥ 2` in range.
-/

namespace OMA.S_oeis_a225768

/-- A225768: for every `n ≥ 1` that is not a nontrivial cube there is a prime of the form
`k^6 + n`, `k ≥ 1` (a case of Bunyakovsky's conjecture). -/
theorem main : ∀ n : ℕ, 1 ≤ n → (∀ g : ℕ, 2 ≤ g → g ^ 3 ≠ n) →
    ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (k ^ 6 + n) := by
  sorry

end OMA.S_oeis_a225768
