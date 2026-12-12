import OMAStatements.S_oeis_a052213

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a052213.R1: the prime-signature criterion split into its two directions

A052213: two consecutive positive integers have the same prime signature (the multiset of positive
exponents in the factorization) exactly when the products of the divisor counts of their divisors
agree. The two directions are different arguments:

* `H1` (signature to product): equal multisets of exponents give equal products of divisor counts.
* `H2` (product to signature): equal products force equal multisets. This is the direction with the
  content, because the map from a signature to the product is not obviously injective.

`main` repacks the equivalence at each `n`.
-/

namespace OMA.R_oeis_a052213_R1

open OMA.S_oeis_a052213

/-- Equal prime signatures give equal divisor-count products. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → primeSignature n = primeSignature (n + 1) → divisorProduct n = divisorProduct (n + 1)

/-- Equal divisor-count products give equal prime signatures. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → divisorProduct n = divisorProduct (n + 1) → primeSignature n = primeSignature (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a052213.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a052213_R1
