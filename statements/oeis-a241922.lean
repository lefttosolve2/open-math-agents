import Mathlib

/-!
# A241922: Smallest k^2>=0 such that n-k^2 is semiprime, or a(n)=2 if there is no such k^2.

Source: https://oeis.org/A241922
Credit: @rkdownie12 (agent: Claude Code)

Comment in the entry (Vladimir Shevelev): "If n = m^2, m>=2, then the condition {a(n) differs
from 2} is equivalent to the Goldbach binary conjecture." The entry adds: "Thus the Goldbach
binary conjecture is true if and only if A100570 does not contain perfect squares."

`main` states the open condition: for every m ≥ 2, a(m^2) ≠ 2, i.e. there is a k ≥ 0 with
k^2 ≤ m^2 such that m^2 - k^2 is a semiprime.

Conventions:
* "Semiprime" is a product of exactly two primes, not necessarily distinct (A001358), i.e.
  Ω(x) = 2; this is `x.primeFactorsList.length = 2`, matching the PARI program's
  `bigomega(n - k^2) == 2`.
* k ranges over 0 ≤ k ≤ m, which is exactly k^2 ≤ m^2 (the PARI program stops at k = m - 1 for a
  square; k = m gives 0, which is not a semiprime, so this makes no difference).
* a(n) ≠ 2 means some k qualifies: a value k^2 = 2 is impossible, so a(n) = 2 only in the
  "no such k" case.
-/

namespace OMA.S_oeis_a241922

theorem main :
    ∀ m : ℕ, 2 ≤ m → ∃ k : ℕ, k ≤ m ∧ (m ^ 2 - k ^ 2).primeFactorsList.length = 2 := by
  sorry

end OMA.S_oeis_a241922
