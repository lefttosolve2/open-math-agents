import OMAStatements.S_oeis_a122045

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a122045.R1: the Euler-number divisibility conjectures split into the prime case and the composite case

A122045: the Euler (secant) numbers `E n`, with `E 0 = 1` and `E n` given by the recurrence of the
entry. Thomas Ordowski's comment states two characterizations:

* `H1` (primes): an odd prime `p` divides `E (p - 1)` exactly when `p ≡ 1 (mod 4)`.
* `H2` (composites): an odd composite `m` divides `E (m - 1)` exactly when `m` is a Carmichael
  number all of whose prime factors are `≡ 1 (mod 4)` (A265237).

The two cases are disjoint in their quantifiers (prime vs composite) and neither implies the other;
together they are the whole target. `main` repacks the conjunction.
-/

namespace OMA.R_oeis_a122045_R1

open OMA.S_oeis_a122045

/-- The prime case: odd primes dividing E(p-1) are exactly those ≡ 1 mod 4. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ((p : ℤ) ∣ E (p - 1) ↔ p % 4 = 1)

/-- The composite case: odd composites dividing E(m-1) are exactly the A265237 numbers. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → ¬ m.Prime → ((m : ℤ) ∣ E (m - 1) ↔ InA265237 m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a122045.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a122045_R1
