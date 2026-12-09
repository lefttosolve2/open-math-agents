import OMAReductions.R_oeis_a401268_R1
import Mathlib

/-!
# Step `oeis-a401268.R1.H1.R1`: split the six identities into two families

`H1` of that reduction is a **six-way conjunction** asserted for every `p` with `LesserTwin p` and `p > 3`:

    3·((p+1)/3) = p + 1
    p = 3·((p+1)/3) - 1
    3·((7p+4)/3) = 7p + 4
    (7p+4)/3 = (p+1)/3 + 3·((p+1)/3) + (3·((p+1)/3) - 1)
    (7p+4)/3 = 7·((p+1)/3) - 1
    (7p+4)/3 = (p+1)/3 + (p+1) + p

The split groups them by the quantity they relate:

* `H1` — the three identities involving `3·((p+1)/3)`, which say that `3` divides `p+1`, that `p` is one less
  than a multiple of `3`, and that `3` divides `7p+4`. These are the **divisibility facts** that the twins
  hypothesis supplies.
* `H2` — the three identities expressing `(7p+4)/3` in terms of `(p+1)/3` and `p`. These are the **substitution
  identities**: once `(p+1)/3` is known to be a natural number, they are pure arithmetic rearrangements.

Ordering the work this way matters: the first family establishes that the integer divisions are exact, which is
exactly what the second family's rearrangements presuppose. `main` conjoins the two families in the original
order.
-/

-- Reduction oeis-a401268.R1.H1.R1 of step oeis-a401268.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a401268_R1_H1_R1

open OMA.S_oeis_a401268

/-- The divisibility family. -/
def H1 : Prop :=
  ∀ p, LesserTwin p → 3 < p →
    3 * ((p + 1) / 3) = p + 1 ∧ p = 3 * ((p + 1) / 3) - 1 ∧ 3 * ((7 * p + 4) / 3) = 7 * p + 4

/-- The substitution family. -/
def H2 : Prop :=
  ∀ p, LesserTwin p → 3 < p →
    (7 * p + 4) / 3 = (p + 1) / 3 + 3 * ((p + 1) / 3) + (3 * ((p + 1) / 3) - 1) ∧
    (7 * p + 4) / 3 = 7 * ((p + 1) / 3) - 1 ∧
    (7 * p + 4) / 3 = (p + 1) / 3 + (p + 1) + p

theorem main : H1 → H2 → OMA.R_oeis_a401268_R1.H1 := by
  intro h1 h2 p hlt hp
  obtain ⟨a, b, c⟩ := h1 p hlt hp
  obtain ⟨d, e, f⟩ := h2 p hlt hp
  exact ⟨a, b, c, d, e, f⟩

end OMA.R_oeis_a401268_R1_H1_R1
