import OMAReductions.R_mo_273976_R1_H2_R2_H1_R1
import Mathlib

/-!
# Step `mo-273976.R1.H2.R2.H1.R1.H2.R1`: split the excluded disjunction

`H2` of that reduction is the signed Mersenne-divisor obstruction for odd prime exponents `exp ≥ 3`: no prime
pair `divisor < factor` dividing `2^exp - 1` satisfies

    divisor ∣ factor - 1  ∨  (factor² ∣ 2^exp - 1 ∧ divisor ∣ factor + 1).

Its conclusion is `¬ (A ∨ B)`, i.e. `¬A ∧ ¬B`, so it splits into the two **exclusions**, which are separate
arithmetic obstructions:

* `H1` — `¬ (divisor ∣ factor - 1)`: the "minus one" congruence fails;
* `H2` — `¬ (factor² ∣ 2^exp - 1 ∧ divisor ∣ factor + 1)`: the "plus one" alternative fails, itself a
  conjunction of a square divisibility and a second congruence.

A proof of either says nothing about the other: they exclude different congruences on `factor`, and `main`
consumes **both** via `Or.elim` on the negated disjunction (`fun h => h.elim h1 h2`), so neither hypothesis is
decorative.
-/

-- Reduction mo-273976.R1.H2.R2.H1.R1.H2.R1 of step mo-273976.R1.H2.R2.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_273976_R1_H2_R2_H1_R1_H2_R1

open OMA.S_mo_273976

/-- The "minus one" exclusion. -/
def H1 : Prop :=
  ∀ exp divisor factor : ℕ, exp.Prime → 3 ≤ exp → divisor.Prime → factor.Prime →
    divisor < factor → divisor ∣ 2 ^ exp - 1 → factor ∣ 2 ^ exp - 1 →
    divisor * (2 * exp * divisor + 1) ≤ 2 ^ exp - 1 →
    ¬ (divisor ∣ factor - 1)

/-- The "plus one" exclusion (with the square divisibility). -/
def H2 : Prop :=
  ∀ exp divisor factor : ℕ, exp.Prime → 3 ≤ exp → divisor.Prime → factor.Prime →
    divisor < factor → divisor ∣ 2 ^ exp - 1 → factor ∣ 2 ^ exp - 1 →
    divisor * (2 * exp * divisor + 1) ≤ 2 ^ exp - 1 →
    ¬ (factor ^ 2 ∣ 2 ^ exp - 1 ∧ divisor ∣ factor + 1)

theorem main : H1 → H2 → OMA.R_mo_273976_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 exp divisor factor he h3 hd hf hlt hdvd hfdvd hb
  exact fun h => h.elim
    (h1 exp divisor factor he h3 hd hf hlt hdvd hfdvd hb)
    (h2 exp divisor factor he h3 hd hf hlt hdvd hfdvd hb)

end OMA.R_mo_273976_R1_H2_R2_H1_R1_H2_R1
