import Mathlib

/-!
# A363059: Numbers k such that the number of divisors of k^2 equals the number of divisors of phi(k), where phi is the Euler totient function

Source: https://oeis.org/A363059
Credit: @FeralDrak

Formalizes the open question behind the OEIS comment on A363059: Amroune et al. (2023)
characterize solutions to this equation and prove that Dickson's conjecture implies that this
sequence is infinite. The question is whether the sequence is infinite, with no hypothesis.

Reference: Z. Amroune, D. Bellaouar and A. Boudaoud, A class of solutions of the equation
d(n^2) = d(phi(n)), Notes on Number Theory and Discrete Mathematics 29 (2023), no. 2, 284-309,
https://doi.org/10.7546/nntdm.2023.29.2.284-309. Its abstract proves only the conditional
statement (Dickson's conjecture implies d(n^2) = d(phi(n)) infinitely often).

Conventions:
* The sequence has offset 1 and lists positive integers (data 1, 5, 57, 74, 202, 292, 394, ...),
  so k ranges over k >= 1. Without `0 < k`, k = 0 would also satisfy the equation, because
  `Nat.divisors 0 = ∅` and `Nat.totient 0 = 0`; this would not change the question.
* d(n), the number of divisors of n, is `(Nat.divisors n).card`.
* phi is `Nat.totient`.
-/

namespace OMA.S_oeis_a363059

/-- The terms of A363059: the positive integers `k` such that `k ^ 2` and `φ k` have the same
number of divisors. -/
def terms : Set ℕ :=
  {k : ℕ | 0 < k ∧ (Nat.divisors (k ^ 2)).card = (Nat.divisors (Nat.totient k)).card}

/-- A363059 is infinite: infinitely many positive integers `k` satisfy `d(k ^ 2) = d(φ(k))`. -/
theorem main : terms.Infinite := by
  sorry

end OMA.S_oeis_a363059
