import Mathlib

/-!
# A105876: primes for which -4 is a primitive root

Source: https://oeis.org/A105876
Credit: @Jakeybakeypants

Conjecture (Comments section, a consequence of Artin's conjecture): the number of
terms `<= N` is asymptotically equivalent to `C * primepi(N)`, where
`C = Product_{p prime} (1 - 1/(p*(p-1)))` is Artin's constant (A005596).

Conventions: -4 is a primitive root modulo the prime p when its multiplicative
order in `ZMod p` is p - 1 (for p = 2 the residue is 0, which has no such order,
and indeed 2 is not a term). Since C is not zero, the asymptotic equivalence
is stated as: the number of terms up to N divided by the number of primes up
to N tends to C.
-/

namespace OMA.S_oeis_a105876

/-- Artin's constant. -/
noncomputable def artinConst : ℝ :=
  ∏' p : {p : ℕ // Nat.Prime p}, (1 - 1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 1)))

/-- The number of terms of A105876 that are at most `N`. -/
noncomputable def count (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter fun p =>
    Nat.Prime p ∧ orderOf (-4 : ZMod p) = p - 1).card

theorem main :
    Filter.Tendsto (fun N : ℕ => (count N : ℝ) / (Nat.primeCounting N : ℝ))
      Filter.atTop (nhds artinConst) := by
  sorry

end OMA.S_oeis_a105876
