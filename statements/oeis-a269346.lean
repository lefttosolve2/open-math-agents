import Mathlib

/-!
# A269346: Perfect cubes that are not the difference of two primes.

Source: https://oeis.org/A269346 (OEIS Foundation, CC BY-SA 4.0)
Credit: @rantech-za

The sequence lists the positive perfect cubes that are not a difference `p - q` of two primes:
343, 729, 1331, 2197, ... Its programs (PARI, Magma, Mathematica) generate it as the odd cubes
`m^3` with `m^3 + 2` composite. Chai Wah Wu (Mar 03 2016) comments:

  It is still an open conjecture that every even number is the difference of 2 primes. On the
  other hand, a computer test shows that all even cubes <= 10^21 can be written as the
  difference of 2 primes. The computer program generating the sequence needs an additional
  part to test for even cubes besides checking that for odd m^3, m^3+2 is composite.

For an odd cube the characterization is elementary (a difference of two odd primes is even, so
an odd difference must be `p - 2`, i.e. `m^3 + 2` prime). The open content is the even case:
every even cube is a difference of two primes. We state the conjecture that the programs
compute the sequence: for every positive cube `m^3` (`m ≥ 1`), `m^3` is not a difference of
two primes if and only if `m^3` is odd and `m^3 + 2` is not prime. Since `m^3 + 2 ≥ 3`, not
prime is the same as composite. The rule reproduces all 10000 terms of the b-file.
Differences are written additively, `p = q + k`, as in the merged statement for A007921.
-/

namespace OMA.S_oeis_a269346

/-- `k` is a difference of two primes: `p = q + k` for some primes `p` and `q`. -/
def IsPrimeDiff (k : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + k

/-- Conjecture (A269346): the positive perfect cubes that are not differences of two primes
are exactly the odd cubes `m^3` with `m^3 + 2` composite. -/
theorem main : ∀ m : ℕ, 1 ≤ m → (¬ IsPrimeDiff (m ^ 3) ↔ (Odd (m ^ 3) ∧ ¬ (m ^ 3 + 2).Prime)) := by
  sorry

end OMA.S_oeis_a269346
