import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Finset.Card

namespace OMA.S_oeis_a246795

/-- The prime with one-based index `n`. Used only for positive indices. -/
noncomputable def primeAt (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

noncomputable def primeGap (n : ℕ) : ℕ :=
  primeAt (n + 1) - primeAt n

/-- A182134 for positive `n`: the primes strictly between `p_n` and
`p_n^(1+1/n)`. The upper comparison is made by taking `n)-th powers. -/
noncomputable def shortPrimeCount (n : ℕ) : ℕ :=
  let p := primeAt n
  ((Finset.range (p ^ (n + 1))).filter fun q =>
    q.Prime ∧ p < q ∧ q ^ n < p ^ (n + 1)).card

/-- A246795 is everywhere positive on its domain. A246793 at a record
gap index `n` is positive exactly when there is a positive `k < n` with
`A182134(n-k) = k`. The domain starts at the second record.
Sources https://oeis.org/A246795, https://oeis.org/A246793 and https://oeis.org/A246785 -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → (∀ i : ℕ, 0 < i → i < n → primeGap i < primeGap n) →
      ∃ k : ℕ, 0 < k ∧ k < n ∧ shortPrimeCount (n - k) = k := by
  sorry

end OMA.S_oeis_a246795
