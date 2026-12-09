import OMAReductions.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1
import Mathlib

/-!
# Step `Arxiv.2110.04263…H2.R1.H2.R1`: split the exponent disjunction

`H2` of that reduction is the odd-digit-product persistence case for `3^b · 5^(c+1) · 7^d / 10`:

    ∀ b c d, (1 ≤ b ∨ 1 ≤ c ∨ 1 ≤ d) → Odd (digitProduct (…)) →
      (digitProduct^[9]) (5 * digitProduct (…)) < 10

Its antecedent is a three-way disjunction over the three exponents, and `(A ∨ B ∨ C) → P` is *logically
equivalent* to `(A → P) ∧ (B → P) ∧ (C → P)`. So the split into the three branches is **exact**, not merely
sound:

* `H1` — `1 ≤ b`, `H2` — `1 ≤ c`, `H3` — `1 ≤ d` (each with the other two exponents arbitrary).

This is a real simplification: each branch supplies a lower bound on **one** exponent, so a persistence-9
estimate can be driven by whichever factor grows (`3^b`), which is not available uniformly in the parent
statement. `main` re-assembles with `rcases … | … | …`, and all three hypotheses are used.
-/

-- Reduction Arxiv.2110.04263.multiplicative_persistence_conjecture.R1.H2.R1.H2.R1 of step
-- Arxiv.2110.04263.multiplicative_persistence_conjecture.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1_H2_R1

open Arxiv.«2110.04263»

/-- The `b`-large branch. -/
def H1 : Prop :=
  ∀ b c d : ℕ, 1 ≤ b →
    Odd (digitProduct (3 ^ b * 5 ^ (c + 1) * 7 ^ d / 10)) →
    (digitProduct^[9]) (5 * digitProduct (3 ^ b * 5 ^ (c + 1) * 7 ^ d / 10)) < 10

/-- The `c`-large branch. -/
def H2 : Prop :=
  ∀ b c d : ℕ, 1 ≤ c →
    Odd (digitProduct (3 ^ b * 5 ^ (c + 1) * 7 ^ d / 10)) →
    (digitProduct^[9]) (5 * digitProduct (3 ^ b * 5 ^ (c + 1) * 7 ^ d / 10)) < 10

/-- The `d`-large branch. -/
def H3 : Prop :=
  ∀ b c d : ℕ, 1 ≤ d →
    Odd (digitProduct (3 ^ b * 5 ^ (c + 1) * 7 ^ d / 10)) →
    (digitProduct^[9]) (5 * digitProduct (3 ^ b * 5 ^ (c + 1) * 7 ^ d / 10)) < 10

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 h3 b c d h
  rcases h with hb | hc | hd
  · exact h1 b c d hb
  · exact h2 b c d hc
  · exact h3 b c d hd

end OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1_H2_R1
