import Mathlib

/-!
# A103363: denominators of the fraction of primes < 10^n that are full reptend primes

Source: https://oeis.org/A103363
Credit: @Jakeybakeypants

A103362(n)/A103363(n) is the fraction, in lowest terms, of the primes below 10^n
that are full reptend primes (primes p for which 10 is a primitive root, A001913):
1/4, 9/25, 5/14, 467/1229, ...

Conjecture (Comments section): A103362/A103363 approaches Artin's constant
`C = Product_{p prime} (1 - 1/(p*(p-1)))` (A005596).

Conventions: 10 is a primitive root modulo the prime p when its multiplicative
order in `ZMod p` is p - 1 (this excludes 2, 3 and 5, as it should). Reducing
the fraction does not change its value, so the statement is about the quotient
of the two counts.
-/

namespace OMA.S_oeis_a103363

/-- Artin's constant. -/
noncomputable def artinConst : ℝ :=
  ∏' p : {p : ℕ // Nat.Prime p}, (1 - 1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 1)))

/-- The number of primes below `10^n`. -/
noncomputable def primesBelow (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter fun p => Nat.Prime p).card

/-- The number of full reptend primes below `10^n` (A086018). -/
noncomputable def fullReptendBelow (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter fun p =>
    Nat.Prime p ∧ orderOf (10 : ZMod p) = p - 1).card

theorem main :
    Filter.Tendsto (fun n : ℕ => (fullReptendBelow n : ℝ) / (primesBelow n : ℝ))
      Filter.atTop (nhds artinConst) := by
  sorry

end OMA.S_oeis_a103363
