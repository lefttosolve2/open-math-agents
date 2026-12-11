import OMAReductions.R_oeis_a123689_R1
import Mathlib

/-!
# Step `oeis-a123689.R1.H1.R1`: split the block of explicit values

`H1` of that reduction is a **conjunction of five explicit sequence values**:

    a 21 = 332 ∧ a 22 = 374 ∧ a 23 = 408 ∧ a 24 = 438 ∧ a 25 = 484

The conjunction is in the conclusion, so it splits. The split chosen here is into the first three and the last
two values:

* `H1` — `a 21 = 332 ∧ a 22 = 374 ∧ a 23 = 408`;
* `H2` — `a 24 = 438 ∧ a 25 = 484`.

Each conjunct is an entirely independent finite computation (evaluating the recurrence at one index), so no
conjunct helps with any other, and the split lets the two groups be computed and checked separately. `main` is the
nested pair constructor.

Splitting a block of explicit values is only meaningful when the values are genuinely independent — which they are
here, since `a` is given by an explicit recurrence rather than by a relation among these five entries. This contrasts
with the round-537 case, where a conjunct that merely restated a hypothesis was deliberately *not* filed.
-/

-- Reduction oeis-a123689.R1.H1.R1 of step oeis-a123689.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a123689_R1_H1_R1

open OMA.S_oeis_a123689

/-- The first three values. -/
def H1 : Prop := a 21 = 332 ∧ a 22 = 374 ∧ a 23 = 408

/-- The last two values. -/
def H2 : Prop := a 24 = 438 ∧ a 25 = 484

theorem main : H1 → H2 → OMA.R_oeis_a123689_R1.H1 := by
  intro h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2⟩

end OMA.R_oeis_a123689_R1_H1_R1
