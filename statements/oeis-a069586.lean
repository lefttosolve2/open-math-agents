import Mathlib

/-!
# A069586: smallest prime power `p^k` (`k ≥ 2`) at distance `n` from
another prime power, or `0`

Source: https://oeis.org/A069586
Credit: @gaudinfrederic

Definition (OEIS): "Smallest prime power p^k (k >= 2) such that there
is a difference of exactly n between p^k and some other prime power
q^m (m >= 2); or 0 if no such q^m exists."

Comments (verbatim in the entry): "The nonzero terms are sure terms,
only the zero terms are conjectured" (M. Marcus) and "Any solution for
the terms that are currently zero is > 10^14" (L. Reeves).

`main` states the conjectured zero terms: for each of the 34 listed
`n` (the positions of `0` in the data), no two prime powers
`p^k, q^m` with `k, m ≥ 2` differ by exactly `n`.

## Encoding

* A difference of exactly `n` is `p ^ k = q ^ m + n` or
  `q ^ m = p ^ k + n`; both disjuncts are denied.
-/

namespace OMA.S_oeis_a069586

/-- The conjectured zero terms of A069586: for each listed `n`, no
prime powers `p^k, q^m` with `k, m ≥ 2` differ by exactly `n`. -/
theorem main :
    ∀ n ∈ ({6, 14, 20, 25, 26, 27, 29, 31, 34, 35, 36, 42, 43, 50, 51,
      52, 53, 58, 59, 62, 66, 67, 68, 69, 70, 71, 75, 78, 80, 81, 82,
      83, 84, 85} : Finset ℕ),
    ∀ p k q m : ℕ, p.Prime → q.Prime → 2 ≤ k → 2 ≤ m →
      p ^ k ≠ q ^ m + n ∧ q ^ m ≠ p ^ k + n := by
  sorry

end OMA.S_oeis_a069586
