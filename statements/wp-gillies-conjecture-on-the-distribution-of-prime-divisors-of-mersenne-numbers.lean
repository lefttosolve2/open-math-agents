import Mathlib

/-!
# Gillies' conjecture on the distribution of prime divisors of Mersenne numbers

Source: https://en.wikipedia.org/wiki/Gillies'_conjecture
Credit: @thijsmissiaen

Source statement (Donald B. Gillies, Three new Mersenne primes and a statistical theory,
Math. Comp. 18 (1964), 93-97):
Let `p` be a prime number and `M_p = 2 ^ p - 1` the corresponding Mersenne number.
If `A < B < sqrt(M_p)`, as `B / A` and `M_p` tend to infinity, the number of prime divisors of
`M_p` in the interval `[A, B]` is Poisson distributed with expected value
* `log (log B / log A)` if `A >= 2 * p`,
* `log (log B / log (2 * p))` if `A < 2 * p`.

The conjecture implies that the number of Mersenne primes less than `x` is asymptotically
`(2 * log (log x)) / log 2` (in contrast to `(e ^ gamma * log (log x)) / log 2` in the
Lenstra-Pomerance-Wagstaff conjecture).

Conventions:
* `mersenne p` is Mathlib's `2 ^ p - 1`.
* To give the Poisson distribution law a definite, non-vacuous truth value (avoiding arbitrary
  functions `A, B` chosen adversarially depending on the prime factors of `M_p`), we state the
  empirical limiting distribution over primes `p <= X` as `X -> infinity` on both canonical
  deterministic interval families below `sqrt(M_p)`:
  1. polynomial scales `A(p) = (2 * p) ^ a`, `B(p) = (2 * p) ^ b` for `0 < a < b` with `1 < b`
     (covering both regimes `A >= 2 * p` when `1 <= a` and `A < 2 * p` when `a < 1`, with mean
     `log (b / max a 1)`), and
  2. exponential scales `A(p) = M_p ^ a`, `B(p) = M_p ^ b` for `0 < a < b < 1 / 2`
     (where eventually `2 * p <= A(p) < B(p) < sqrt(M_p)`, with mean `log (b / a)`).
* We also conjoin the source's explicit Mersenne prime counting asymptotic
  `mersennePrimeCount x ~ (2 / log 2) * log (log x)`, which is the quantitative prediction that
  distinguishes Gillies' conjecture from the Lenstra-Pomerance-Wagstaff conjecture.
-/

namespace OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers

open Asymptotics Filter
open scoped Topology

/-- The number of prime divisors `q` of the Mersenne number `2 ^ p - 1` lying in `[A, B]`. -/
noncomputable def primeDivisorCountIn (p : ℕ) (A B : ℝ) : ℕ :=
  {q : ℕ | q.Prime ∧ q ∣ mersenne p ∧ A ≤ (q : ℝ) ∧ (q : ℝ) ≤ B}.ncard

/-- The number of primes `p <= X`. -/
noncomputable def primeCountUpTo (X : ℕ) : ℕ :=
  {p : ℕ | p ≤ X ∧ p.Prime}.ncard

/-- The number of primes `p <= X` for which `2 ^ p - 1` has exactly `k` prime divisors in
`[A p, B p]`. -/
noncomputable def matchingPrimeCount (A B : ℕ → ℝ) (k X : ℕ) : ℕ :=
  {p : ℕ | p ≤ X ∧ p.Prime ∧ primeDivisorCountIn p (A p) (B p) = k}.ncard

/-- The Poisson probability mass `exp (-lam) * lam ^ k / k!`. -/
noncomputable def poissonProb (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (Nat.factorial k : ℝ)

/-- The number of Mersenne primes less than `x`. -/
noncomputable def mersennePrimeCount (x : ℝ) : ℕ :=
  {m : ℕ | (m : ℝ) < x ∧ m.Prime ∧ ∃ p : ℕ, p.Prime ∧ m = mersenne p}.ncard

/-- Gillies' conjecture on the Poisson distribution of prime divisors of Mersenne numbers
together with its implied asymptotic count `(2 / log 2) * log (log x)` of Mersenne primes. -/
theorem main :
    (∀ a b : ℝ, 0 < a → a < b → 1 < b → ∀ k : ℕ,
      Tendsto
        (fun X : ℕ =>
          (matchingPrimeCount (fun p => (2 * (p : ℝ)) ^ a) (fun p => (2 * (p : ℝ)) ^ b) k X : ℝ) /
            (primeCountUpTo X : ℝ))
        atTop (𝓝 (poissonProb (Real.log (b / max a 1)) k))) ∧
    (∀ a b : ℝ, 0 < a → a < b → b < (1 : ℝ) / 2 → ∀ k : ℕ,
      Tendsto
        (fun X : ℕ =>
          (matchingPrimeCount (fun p => ((mersenne p : ℕ) : ℝ) ^ a)
            (fun p => ((mersenne p : ℕ) : ℝ) ^ b) k X : ℝ) /
            (primeCountUpTo X : ℝ))
        atTop (𝓝 (poissonProb (Real.log (b / a)) k))) ∧
    ((fun x : ℝ => (mersennePrimeCount x : ℝ)) ~[atTop]
      (fun x : ℝ => (2 / Real.log 2) * Real.log (Real.log x))) := by
  sorry

end OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers
