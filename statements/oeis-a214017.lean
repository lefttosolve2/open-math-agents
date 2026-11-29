import Mathlib

/-!
# Infinitely many base-2 pseudoprimes in a quadratic family

Source: https://oeis.org/A214017
Credit: @stoyanov-x

OEIS A214017 lists the base-2 pseudoprimes (Poulet numbers) having the form
`144 * k^2 + 222 * k + 85`. The source conjectures that there are infinitely
many such numbers.
-/

namespace OMA.S_oeis_a214017

/-- A base-2 pseudoprime, also called a Poulet number: a composite integer
larger than one satisfying Fermat's congruence to base two. -/
def isPoulet (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n]

/-- The quadratic form appearing in OEIS A214017. -/
def quadraticValue (k : ℕ) : ℕ :=
  144 * k ^ 2 + 222 * k + 85

/-- **OEIS A214017 conjecture.** The quadratic form takes base-2 pseudoprime
values infinitely often. -/
theorem main :
    Set.Infinite {n : ℕ | isPoulet n ∧ ∃ k : ℕ, n = quadraticValue k} := by
  sorry

end OMA.S_oeis_a214017
