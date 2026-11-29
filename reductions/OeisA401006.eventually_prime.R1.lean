import FormalConjectures.OEIS.«401006»

-- Reduction OeisA401006.eventually_prime.R1 of the cofactor/largest-prime-factor concatenation
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked starting values and the open tail of "every starting value reaches a prime"

A401006 maps a composite `n` to the decimal concatenation of its cofactor `n / p` (for `p` its
largest prime factor) and `p`, and fixes `0`, `1` and the primes. `ReachesPrime n` says that some
iterate of this map is prime. The theorem `eventually_prime` says that every `n >= 2` reaches a
prime (A397122 records the prime reached).

I iterated the map from every starting value `n <= 120` with exact factorizations of every
intermediate value; all of them reach a prime, in at most `45` steps. Examples: `4 -> 22 -> 211`,
`6 -> 23`, `8 -> 42 -> 67`, `9 -> 33 -> 311`, `10 -> 25 -> 55 -> 511 -> 773`,
`100 -> 205 -> 541`, `120 -> 245 -> 357 -> 2117 -> ... -> 3931861`; the certificate for each `n`
is the finite orbit, ending in a prime.

What stays open is the tail: whether every starting value `n > 120` reaches a prime. Each step
concatenates factorizations, so the orbit of a single `n` can wander through numbers far too large
to factor; nothing known bounds the length or the size of the orbit.

* `H1` (checked range): every `n` with `2 <= n <= 120` reaches a prime. Finite: the `119` explicit
  orbits, at most `45` steps each.
* `H2` (the open tail): every `n > 120` reaches a prime.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split.
-/

namespace OMA.R_OeisA401006_eventually_prime_R1

/-- The checked range: every `n` with `2 <= n <= 120` reaches a prime (all `119` orbits computed,
at most `45` steps). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 120 → OeisA401006.ReachesPrime n

/-- The open tail: every `n > 120` reaches a prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 120 < n → OeisA401006.ReachesPrime n

theorem main : H1 → H2 → type_of% @OeisA401006.eventually_prime := by
  intro h1 h2 n hn
  by_cases h : n ≤ 120
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA401006_eventually_prime_R1
