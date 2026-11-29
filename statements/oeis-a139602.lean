import Mathlib

/-!
# A139602: smallest prime `p` with `p ± 6n` prime and no earlier
pair `p ± 6k`

Source: https://oeis.org/A139602
Credit: @gaudinfrederic

Definition (OEIS): "The smallest prime p that makes the pair p + 6n,
p - 6n both primes while no other pair of p + 6k, p - 6k,
0 < k < n [is] both primes."

Comment (verbatim in the entry, C. R. Greathouse IV): "Dickson's
conjecture implies that this sequence is infinite."

`main` states this open assertion: for every `n ≥ 1` there is a
prime `p` such that `p - 6n` and `p + 6n` are both prime while for no
`0 < k < n` are `p - 6k` and `p + 6k` both prime — i.e. `a(n)`
exists for every `n`.

## Encoding

* `p - 6k` uses natural subtraction; `Nat.Prime` of a number `< 2` is
  false, so terms with `p - 6k ≤ 0` contribute nothing.
-/

namespace OMA.S_oeis_a139602

/-- The assertion recorded in A139602 (implied by Dickson): for every
`n ≥ 1` there is a prime `p` such that `p ± 6n` are both prime and
for no `0 < k < n` are `p ± 6k` both prime. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧
      (p - 6 * n).Prime ∧ (p + 6 * n).Prime ∧
      ∀ k : ℕ, 0 < k → k < n →
        ¬ ((p - 6 * k).Prime ∧ (p + 6 * k).Prime) := by
  sorry

end OMA.S_oeis_a139602
