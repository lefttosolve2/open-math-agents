import OMAReductions.R_oeis_a279144_R1_H2_R2_H1_R1
import Mathlib

/-!
# Step `oeis-a279144…H2.R2.H1.R1.H1.R1`: split the three concrete evaluations

`H1` of that reduction is a **three-way conclusion-conjunction** at a single fixed argument triple `(137, 12, ·, 0)`:

    cell 137 12 3 0 = false ∧ cell 137 12 5 0 = false ∧ cell 137 12 9 0 = false

The conjunction is at the top level of the conclusion, so it splits into the three evaluations, one per parameter
value `3`, `5`, `9`:

* `H1` — `cell 137 12 3 0 = false`;
* `H2` — `cell 137 12 5 0 = false` and `cell 137 12 9 0 = false`.

Each conjunct is an independent finite computation at a different argument, so no one of them helps with another.
`main` is the nested pair constructor and uses all three.

This complements the sibling reduction of round 585, which halved the **quantified** step
`∀ t ≥ 13, cell 137 t · 0 = false`; this file reduces the **base** evaluation at `t = 12`, so between them the
`t = 12` and `t ≥ 13` cases of the family are both decomposed.
-/

-- Reduction oeis-a279144.R1.H2.R2.H1.R1.H1.R1 of step oeis-a279144.R1.H2.R2.H1.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a279144_R1_H2_R2_H1_R1_H1_R1

open OMA.S_oeis_a279144

/-- The evaluation at parameter `3`. -/
def H1 : Prop := cell 137 12 3 0 = false

/-- The evaluations at parameters `5` and `9`. -/
def H2 : Prop := cell 137 12 5 0 = false ∧ cell 137 12 9 0 = false

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2.1, h2.2⟩

end OMA.R_oeis_a279144_R1_H2_R2_H1_R1_H1_R1
