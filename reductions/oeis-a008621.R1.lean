import OMAStatements.S_oeis_a008621

-- Reduction oeis-a008621.R1 of A008621: Expansion of 1/((1-x)*(1-x^4)).
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Oppermann's conjecture: a verified prefix and the two interval tails

Oppermann's conjecture asks, for every `n > 1`, for a prime strictly between `n (n - 1)` and
`n ^ 2` (the left interval) and a prime strictly between `n ^ 2` and `n * (n + 1)` (the right
interval). The two intervals are genuinely different problems: a prime in the left interval is a
prime just below a square, in the right interval a prime just above it, and neither half implies
the other.

* `H1` is the **verified prefix**: for every `2 ≤ n ≤ 100` both intervals contain a prime, with
  the least such primes as explicit witnesses (`3` and `5` at `n = 2`, `9901` and `10007` at
  `n = 100`). This part is elementary and unconditional: each witness prime is far below `2 ^ 16`,
  so its primality is decidable by kernel computation.
* `H2` is the **left tail**: a prime in `(n (n - 1), n ^ 2)` for every `n > 100`. This is an open
  core (a Hoheisel-type prime density statement far beyond current unconditional results, the
  interval having relative width about `1 / n`).
* `H3` is the **right tail**: a prime in `(n ^ 2, n * (n + 1))` for every `n > 100`. Also an open
  core, independent of `H2`.

The prefix bound `100` is chosen so that the witnesses stay small while the two tails begin only
where the verified range ends.
-/

namespace OMA.R_oeis_a008621_R1

/-- Oppermann's conjecture on the verified range `2 ≤ n ≤ 100`: both intervals contain a prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 100 →
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))

/-- The left tail: a prime strictly between `n (n - 1)` and `n ^ 2` for every `n > 100`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2

/-- The right tail: a prime strictly between `n ^ 2` and `n * (n + 1)` for every `n > 100`. -/
def H3 : Prop :=
  ∀ n : ℕ, 100 < n →
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a008621.main := by
  intro h1 h2 h3 n hn
  by_cases hle : n ≤ 100
  · exact h1 n hn hle
  · exact ⟨h2 n (by omega), h3 n (by omega)⟩

end OMA.R_oeis_a008621_R1
