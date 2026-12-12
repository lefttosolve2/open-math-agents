import OMAReductions.R_oeis_a273616_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a273616.R1.H2.R1.H2.R1`: split the `m` and `4m` representations

`H2` of that reduction ends in a **conclusion-conjunction**: for every `p` in the distinguished pair set and
every `m > 1000` with `m % 8 = 7`, both

* there are `x y z w` with `m = x² + y² + z² + w²` and `IsSquare ((p₁ x² + p₂ y²) z)`, and
* there are `x y z w` with `4m = x² + y² + z² + w²` and the same square condition

hold. The conjunction is in the conclusion (after all quantifiers), so it splits into the two representation
claims, which are independent:

* `H1` — the representation of **`m`** itself;
* `H2` — the representation of **`4m`**.

Neither follows from the other: a four-square representation of `m` does not give one of `4m` with the extra
square condition (scaling all four squares by 4 gives a representation of `4m`, but the condition
`IsSquare ((p₁x² + p₂y²)z)` is not preserved under that scaling). `main` is the pair constructor after the two
quantifiers.
-/

-- Reduction oeis-a273616.R1.H2.R1.H2.R1 of step oeis-a273616.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a273616_R1_H2_R1_H2_R1

open OMA.S_oeis_a273616

/-- The representation claim for `m`. -/
def H1 : Prop :=
  ∀ p ∈ pairs, ∀ m : ℕ, m % 8 = 7 → 1000 < m →
    ∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((p.1 * x ^ 2 + p.2 * y ^ 2) * z)

/-- The representation claim for `4m`. -/
def H2 : Prop :=
  ∀ p ∈ pairs, ∀ m : ℕ, m % 8 = 7 → 1000 < m →
    ∃ x y z w : ℕ, 4 * m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((p.1 * x ^ 2 + p.2 * y ^ 2) * z)

theorem main : H1 → H2 → OMA.R_oeis_a273616_R1_H2_R1.H2 := by
  intro h1 h2 p hp m hm hgt
  exact ⟨h1 p hp m hm hgt, h2 p hp m hm hgt⟩

end OMA.R_oeis_a273616_R1_H2_R1_H2_R1
