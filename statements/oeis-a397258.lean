import Mathlib

/-!
# A397258: Indices of late birds in Buss's sequence B = A067836: numbers m such that all smaller primes have occurred before B(m).

Source: https://oeis.org/A397258
Credit: @moopmopper

Comment in the entry: It might seem more natural to consider terms rather than primes in
the name. Conjecturally (i.e., if B lists all and only primes), the two are equivalent, i.e.,
this is the list of m such that B(k) >= B(m) for all k > m (and we know that equality is
excluded). [...]

Conventions:
* B = A067836, offset 1, as defined there: B(1) = 2 and, for n >= 2,
  B(n) = nextprime(f(n) + 1) - f(n), where f(n) = B(1) * ... * B(n-1) and nextprime(x) is the
  smallest prime > x. Here `prodB n` is B(1) * ... * B(n), so f(n) = `prodB (n - 1)`;
  `B 0 = 0` is an unused junk value.
* m (>= 1) is a late bird (the entry's definition, primes version) when every prime smaller
  than B(m) equals B(j) for some index 1 <= j < m.
* The conjecture formalized is the equivalence stated in the comment: m is a late bird exactly
  when B(m) <= B(k) for every k > m (terms version). The entry derives it from Buss's
  conjecture (B lists all and only primes), which is not assumed here.
* Sanity check: B = 2, 3, 5, 7, 13, 11, 17, ... ; m = 5 (B(5) = 13) is not a late bird because
  11 = B(6) appears later, and indeed B(6) < B(5).
-/

namespace OMA.S_oeis_a397258

/-- `nextPrime x` is the smallest prime strictly greater than `x`. -/
def nextPrime (x : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (x + 1))

/-- `prodB n = B(1) * B(2) * ... * B(n)`, with `prodB 0 = 1`. -/
def prodB : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => prodB (n + 1) * (nextPrime (prodB (n + 1) + 1) - prodB (n + 1))

/-- Buss's sequence A067836 (offset 1): `B 1 = 2`, and for `n ≥ 2`,
`B n = nextprime(f(n) + 1) - f(n)` with `f(n) = B(1) * ... * B(n - 1) = prodB (n - 1)`.
`B 0 = 0` is an unused junk value. -/
def B : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => nextPrime (prodB (n + 1) + 1) - prodB (n + 1)

/-- `m` is a late bird: every prime smaller than `B m` occurs as `B j` for some `1 ≤ j < m`. -/
def IsLateBird (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p < B m → ∃ j : ℕ, 1 ≤ j ∧ j < m ∧ B j = p

theorem main : ∀ m : ℕ, 1 ≤ m → (IsLateBird m ↔ ∀ k : ℕ, m < k → B m ≤ B k) := by
  sorry

end OMA.S_oeis_a397258
