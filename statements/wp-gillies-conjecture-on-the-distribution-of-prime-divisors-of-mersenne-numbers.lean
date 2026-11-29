import Mathlib

/-!
# Gillies' conjecture on the distribution of prime divisors of Mersenne numbers

Source: https://en.wikipedia.org/wiki/Gillies'_conjecture (Wikipedia, CC BY-SA 4.0)
Credit: @coolab342

Original statement, made by Donald B. Gillies in 1964. Write `M_p = 2 ^ p - 1` for a prime `p`.
If `A < B < sqrt(M_p)`, then as `B / A` and `M_p` tend to infinity, the number of prime divisors of
`M_p` in the interval `[A, B]` is Poisson-distributed with mean asymptotic to

* `log (log B / log A)` if `A >= 2 p`, and
* `log (log B / log 2 p)` if `A < 2 p`.

The source also records that this conjecture would imply that the number of Mersenne primes less
than `x` is asymptotic to `(2 / log 2) * log (log x)`, and it contrasts this constant `2 / log 2`
with the constant `e ^ gamma / log 2` of the Lenstra-Pomerance-Wagstaff conjecture.

Modelling choices:

* A Mersenne prime is a prime of the form `2 ^ p - 1` with `p` prime; it is therefore counted
  through its exponent `p`, and the count below `x` is the number of primes `p` with
  `2 ^ p - 1 < x`. That is the source's own reading of the phrase less than `x`.
* The formalized proposition is the consequence for the number of Mersenne primes below `x` that
  the source itself derives from the conjecture. The Poisson-distribution form above is a
  statement about a random model (it says that a count is distributed in a certain way as
  `M_p` tends to infinity) rather than a proposition about a fixed mathematical object, so the
  consequence is the part of the source that has a definite truth value; the constant `2 / log 2`
  that appears in it is exactly what distinguishes Gillies' conjecture from
  Lenstra-Pomerance-Wagstaff.
* Asymptotic equivalence is `Asymptotics.IsEquivalent atTop` of the two real-valued functions,
  that is the ratio tends to one; the count is transported to `ℝ` by the coercion.
-/

namespace OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers

open Filter Asymptotics
open scoped Topology

/-- The number of Mersenne primes `2 ^ p - 1`, with `p` prime, that are below the real number `x`:
this is the function whose asymptotic growth Gillies' conjecture predicts as
`(2 / log 2) * log (log x)`. -/
noncomputable def mersennePrimeCount (x : ℝ) : ℕ :=
  Nat.card {p : ℕ | p.Prime ∧ (2 ^ p - 1).Prime ∧ ((2 ^ p - 1 : ℕ) : ℝ) < x}

/-- Gillies' conjecture, in the form of the consequence for the number of Mersenne primes below
`x` that the source states: that count grows like `(2 / log 2) * log (log x)`. -/
theorem main :
    (fun x : ℝ => (mersennePrimeCount x : ℝ)) ~[atTop]
      (fun x : ℝ => (2 / Real.log 2) * Real.log (Real.log x)) := by
  sorry

end OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers
