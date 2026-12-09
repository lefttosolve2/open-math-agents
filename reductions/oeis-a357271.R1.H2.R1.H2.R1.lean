import OMAReductions.R_oeis_a357271_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a357271.R1.H2.R1.H2.R1`: split the three witness instances

`H2` of that reduction is a **conclusion-conjunction** of three independent existence claims:

    (∃ I : Instance 10, numStable I = 1000) ∧
    (∃ I : Instance 12, numStable I = 6472) ∧
    (∃ I : Instance 16, numStable I = 195472)

The conjunction is in the conclusion, so it splits into the three claims — one per size. They are independent
in a strong sense: each quantifies over a **different instance type** (`Instance 10`, `Instance 12`,
`Instance 16`) and asserts a **different** stability count, so no witness for one size can serve another, and
a proof of one leaves the other two entirely open. Each is a finite search at its own size.

`main` is the nested pair constructor.
-/

-- Reduction oeis-a357271.R1.H2.R1.H2.R1 of step oeis-a357271.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a357271_R1_H2_R1_H2_R1

open OMA.S_oeis_a357271

/-- The size-10 witness. -/
def H1 : Prop := ∃ I : Instance 10, numStable I = 1000

/-- The size-12 witness. -/
def H2 : Prop := ∃ I : Instance 12, numStable I = 6472

/-- The size-16 witness. -/
def H3 : Prop := ∃ I : Instance 16, numStable I = 195472

theorem main : H1 → H2 → H3 → OMA.R_oeis_a357271_R1_H2_R1.H2 := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a357271_R1_H2_R1_H2_R1
