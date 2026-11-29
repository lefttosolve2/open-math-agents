import Mathlib

/-!
# A064237: numbers k such that k! + 1 is divisible by a square

Source: https://oeis.org/A064237
Credit: @gaudinfrederic

Conjecture (verbatim in the entry, Robert Israel): "Contains
A007540(n)-1 for all n. That sequence is conjectured to be infinite."

A007540 is the sequence of Wilson primes: primes `p` with
`p^2 ∣ (p-1)! + 1`; Wilson's theorem gives `(p-1)! + 1 ≡ 0 (mod p)`, and
`p` is a Wilson prime when the congruence holds modulo `p^2`, which is
exactly the condition that `k! + 1` with `k = p - 1` is divisible by the
square `p^2`. `main` states the verbatim conjecture that there are
infinitely many Wilson primes; it would follow that A064237 is
infinite.

## Encoding

* `WilsonPrime p`: `Nat.Prime p ∧ p^2 ∣ (p - 1)! + 1`.
* `main`: the set of Wilson primes is infinite.
-/

namespace OMA.S_oeis_a064237

/-- A Wilson prime: `p^2` divides `(p - 1)! + 1`. -/
def WilsonPrime (p : ℕ) : Prop := Nat.Prime p ∧ p ^ 2 ∣ Nat.factorial (p - 1) + 1

/-- The conjecture cited in A064237: infinitely many Wilson primes. -/
theorem main : {p : ℕ | WilsonPrime p}.Infinite := by
  sorry

end OMA.S_oeis_a064237
