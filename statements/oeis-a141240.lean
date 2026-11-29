import Mathlib

/-!
# A141240: iterated "least prime" construction starting at 31

Source: https://oeis.org/A141240
Credit: @gaudinfrederic

Definition (OEIS): starting with `P(0) = 31`, `k(n)` is such that
`k(n) * P(n-1) * (k(n) * P(n-1) - 1) - 1` is the least prime, and that
prime is `P(n)`; the sequence gives the values `k(n)`.

Conjecture (verbatim in the entry): "Under the Bunyakovsky conjecture,
a(n) exists for every n." `main` states the conjectured existence:
the process never terminates, i.e. for every `n` the least prime of
the form `k * P(n-1) * (k * P(n-1) - 1) - 1` exists.

## Encoding

* `StepSet p`: the set of primes of the form `k * p * (k * p - 1) - 1`
  with `k ≥ 1`.
* `main`: there is a sequence `P` with `P 0 = 31` such that `P (n+1)`
  is always the least element of `StepSet (P n)`; in particular every
  `StepSet (P n)` is nonempty, so `a(n)` exists for every `n`.
-/

namespace OMA.S_oeis_a141240

/-- The primes `k * p * (k * p - 1) - 1` with `k ≥ 1`: the candidate
pool for the next term of the A141240 construction. -/
def StepSet (p : ℕ) : Set ℕ :=
  {q | ∃ k : ℕ, 1 ≤ k ∧ q = k * p * (k * p - 1) - 1 ∧ Nat.Prime q}

/-- The conjecture in A141240 implied by the Bunyakovsky conjecture:
the iterated least-prime construction starting at `P(0) = 31`
produces a term at every step. -/
theorem main :
    ∃ P : ℕ → ℕ, P 0 = 31 ∧
      ∀ n : ℕ, IsLeast (StepSet (P n)) (P (n + 1)) := by
  sorry

end OMA.S_oeis_a141240
