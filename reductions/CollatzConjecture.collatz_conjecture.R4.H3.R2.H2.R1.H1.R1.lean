import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1
import Mathlib

/-!
# Step `Collatz…R4.H3.R2.H2.R1.H1.R1`: split the three claims about `(8b-1)/3`

`H1` of that reduction is a **three-way conclusion-conjunction** for `b ≡ 5 (mod 432)`, concerning the transformed
value `t b = (8b - 1) / 3`:

    (t b) % 1152 = 13  ∧  Odd (t b)  ∧  collatzStep^[4] (t b) = b

The conjunction is at the top level of the conclusion, so it splits into three facts of different kinds:

* `H1` — the **residue** `(t b) % 1152 = 13`, an arithmetic congruence locating `t b` in a specific class mod `1152`
  (note `1152 = 432 · 8 / 3`, so this ties the `b`-class mod `432` to a `t`-class mod `1152`);
* `H2` — the **parity** `Odd (t b)`, which is what makes the subsequent Collatz step a `3x+1` rather than a halving;
* `H3` — the **orbit identity** `collatzStep^[4] (t b) = b`, the actual return of the four-step orbit to `b`.

They are independent obligations: the congruence constrains `t b` mod `1152`, parity constrains it mod 2, and the
orbit identity is a statement about four iterations of the map — none implies another. `main` is the nested triple
pair constructor, and all three are used, so no branch is decorative.
-/

-- Reduction CollatzConjecture.collatz_conjecture.R4.H3.R2.H2.R1.H1.R1 of step
-- CollatzConjecture.collatz_conjecture.R4.H3.R2.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1_H1_R1

open CollatzConjecture

/-- The residue class of `(8b-1)/3` modulo `1152`. -/
def H1 : Prop := ∀ b : ℕ, b % 432 = 5 → ((8 * b - 1) / 3) % 1152 = 13

/-- Parity of `(8b-1)/3`. -/
def H2 : Prop := ∀ b : ℕ, b % 432 = 5 → Odd ((8 * b - 1) / 3)

/-- The four-step orbit identity. -/
def H3 : Prop := ∀ b : ℕ, b % 432 = 5 → collatzStep^[4] ((8 * b - 1) / 3) = b

theorem main : H1 → H2 → H3 →
    OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1.H1 := by
  intro h1 h2 h3 b hb
  exact ⟨h1 b hb, h2 b hb, h3 b hb⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1_H1_R1
