import OMAReductions.R_oeis_a003001_R1_H2_R1_H1_R1
import Mathlib

/-!
# Step `oeis-a003001.R1.H2.R1.H1.R1.H2.R1`: split the exterior disjunction

`H2` of that reduction is the **exterior** case of the exponent box:

    ∀ a b d, a ≥ 41 ∨ b ≥ 31 ∨ d ≥ 21 → p10^[10] (2^a · 3^b · 7^d) < 10

Its antecedent is a three-way disjunction, and a statement `(A ∨ B ∨ C) → P` is *logically equivalent* to
`(A → P) ∧ (B → P) ∧ (C → P)`. So the split into the three single-parameter cases is exact, not merely sound:

* `H1` — `a ≥ 41` alone,
* `H2` — `b ≥ 31` alone,
* `H3` — `d ≥ 21` alone.

This is a genuine simplification: each branch fixes one exponent to be large and leaves the other two
arbitrary, whereas the parent statement must handle the union. A persistence-10 argument depending on which
exponent is large — for instance on the growth of `2^a` versus `7^d` — can be given once per branch, and
`main` re-assembles with `Or.elim` twice. All three hypotheses are used, so none is decorative.
-/

-- Reduction oeis-a003001.R1.H2.R1.H1.R1.H2.R1 of step oeis-a003001.R1.H2.R1.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a003001_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a003001 (p10)

/-- The `a`-large branch. -/
def H1 : Prop :=
  ∀ a b d : ℕ, a ≥ 41 → p10^[10] (2 ^ a * 3 ^ b * 7 ^ d) < 10

/-- The `b`-large branch. -/
def H2 : Prop :=
  ∀ a b d : ℕ, b ≥ 31 → p10^[10] (2 ^ a * 3 ^ b * 7 ^ d) < 10

/-- The `d`-large branch. -/
def H3 : Prop :=
  ∀ a b d : ℕ, d ≥ 21 → p10^[10] (2 ^ a * 3 ^ b * 7 ^ d) < 10

theorem main : H1 → H2 → H3 → OMA.R_oeis_a003001_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 a b d h
  rcases h with ha | hb | hd
  · exact h1 a b d ha
  · exact h2 a b d hb
  · exact h3 a b d hd

end OMA.R_oeis_a003001_R1_H2_R1_H1_R1_H2_R1
