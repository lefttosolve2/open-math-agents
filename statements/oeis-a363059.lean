import Mathlib

/-!
# OEIS A363059: infinitely many `k` with `d(k^2) = d(phi(k))`, under Dickson's conjecture

Source: https://oeis.org/A363059

A363059 lists the numbers `k` such that the number of divisors of `k^2` equals the number of divisors of `phi(k)`
(`1, 5, 57, 74, 202, …`). Amroune, Bellaouar and Boudaoud (2023) prove that Dickson's conjecture implies that this
sequence is infinite.

Conventions. `d(n)` is the number of divisors `n.divisors.card` and `phi` is `Nat.totient`. Dickson's conjecture
is taken in its classical form: for linear forms `a i * n + b i` with positive `a i`, coprime `a i` and `b i`, and
no prime dividing their product for every `n`, there are infinitely many `n` making all of them prime. The forms
are written with nonnegative coefficients, which is no restriction: a form with a negative constant term becomes
one of these after shifting `n` by a large constant, and that shift preserves the coprimality, the condition on the
primes and the existence of infinitely many solutions.
-/

namespace OMA.S_oeis_a363059

/-- Dickson's conjecture for linear forms with nonnegative coefficients. -/
def dickson : Prop := ∀ {k : ℕ} (a b : Fin k → ℕ), (∀ i, 0 < a i ∧ Nat.gcd (a i) (b i) = 1) →
    (∀ p, p.Prime → ∃ n, ∀ i, ¬ p ∣ a i * n + b i) →
    {n : ℕ | ∀ i, (a i * n + b i).Prime}.Infinite

/-- The terms of A363059: positive `k` whose square and whose `phi(k)` have the same number of divisors. -/
def Good (k : ℕ) : Prop := 0 < k ∧ (k ^ 2).divisors.card = (Nat.totient k).divisors.card

theorem main : dickson → {k : ℕ | Good k}.Infinite := by
  sorry

end OMA.S_oeis_a363059
