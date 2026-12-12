import Mathlib

/-!
# A353794: a(n) = A353791(sigma(A003961(n))), where A353791(n) = A003958(n) * A064989(n)

Source: https://oeis.org/A353794
Credit: @grokbotmath

Conjecture (comment in A353794): "It is conjectured that a(n) is not a multiple of A353793(n) on
any other n except on n=1."

Definitions, as given in the OEIS entries (offset 1):
* `A003961(n)`: fully multiplicative, every prime `p` replaced by the next prime
  (`p^e ↦ q^e`, `q` the least prime larger than `p`).
* `A003958(n)`: multiplicative with `a(p^e) = (p-1)^e`.
* `A064989(n)`: multiplicative with `a(2^e) = 1` and `a(p^e) = q^e` for odd primes `p`, where
  `q` is the largest prime less than `p`.
* `A353791(n) = A003958(n) * A064989(n)`.
* `A353794(n) = A353791(sigma(A003961(n)))`, `sigma` the sum of divisors.
* `A353793(n)`: multiplicative with `a(p^e) = ((q-1)*p)^e`, `q` the least prime larger than `p`.

A multiplicative function given on prime powers is written as the product over the prime factors
`p` of `n` of its value at `p ^ (p-adic valuation of n)`.
-/

namespace OMA.S_oeis_a353794

/-- The least prime larger than `p` (A151800). -/
def nextPrime (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p + 1))

/-- The largest prime less than `p` (used for odd primes `p`, where it exists). -/
def prevPrime (p : ℕ) : ℕ := Nat.findGreatest Nat.Prime (p - 1)

/-- A003961: replace every prime `p` in the factorization of `n` by the next prime. -/
def A003961 (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, nextPrime p ^ padicValNat p n

/-- A003958: multiplicative with `a(p^e) = (p-1)^e`. -/
def A003958 (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p - 1) ^ padicValNat p n

/-- A064989: multiplicative with `a(2^e) = 1` and `a(p^e) = prevprime(p)^e` for odd primes `p`. -/
def A064989 (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (if p = 2 then 1 else prevPrime p) ^ padicValNat p n

/-- A353791(n) = A003958(n) * A064989(n). -/
def A353791 (n : ℕ) : ℕ := A003958 n * A064989 n

/-- A353794(n) = A353791(sigma(A003961(n))). -/
def A353794 (n : ℕ) : ℕ := A353791 (∑ d ∈ (A003961 n).divisors, d)

/-- A353793: multiplicative with `a(p^e) = ((q-1)*p)^e`, `q` the least prime larger than `p`. -/
def A353793 (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, ((nextPrime p - 1) * p) ^ padicValNat p n

/-- Conjecture: for `n ≥ 1`, `A353793(n)` divides `A353794(n)` only for `n = 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → A353793 n ∣ A353794 n → n = 1 := by
  sorry

end OMA.S_oeis_a353794
