import Mathlib

/-!
# A361931: a(n) is the smallest number k such that A361929(k) = prime(n), or -1 if no such prime exists.

Source: https://oeis.org/A361931
Credit: @bufoproover

Write b(n) for A361929(n). The sequence starts at index 1 with b(1) = 2.
For n > 1, put c = gcd(n - 1, b(n - 1)). Then b(n) is the least integer
greater than 1 that is coprime to each of b(n - c), ..., b(n - 1),
including both endpoints. ([oeis.org](https://oeis.org/A361929))

A361931 records the first occurrence of the nth prime, numbering the primes
from 1 with 2 first, and uses -1 if that prime never occurs. The conjecture
is that all primes appear in A361929: for each prime p, there is a positive
index k with b(k) = p. Any such index witnesses occurrence. ([oeis.org](https://oeis.org/A361931))

The recursion stores the first n + 1 terms in reverse order. The value at
index 0 is a placeholder and does not count as an occurrence.
-/

namespace OMA.S_oeis_a361931

noncomputable def reversedPrefix : ℕ → List ℕ
  | 0 => [2]
  | n + 1 =>
      let prev := reversedPrefix n
      let recent := prev.take (Nat.gcd (n + 1) (prev.headD 0))
      let next := sInf {m : ℕ | 1 < m ∧ ∀ q ∈ recent, Nat.Coprime m q}
      next :: prev

noncomputable def a361929 : ℕ → ℕ
  | 0 => 0
  | n + 1 => (reversedPrefix n).headD 0

theorem main : ∀ p : ℕ, Nat.Prime p → ∃ k : ℕ, 0 < k ∧ a361929 k = p := by
  sorry

end OMA.S_oeis_a361931
