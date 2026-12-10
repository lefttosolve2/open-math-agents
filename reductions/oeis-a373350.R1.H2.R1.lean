import OMAReductions.R_oeis_a373350_R1
import Mathlib

/-!
# Step `oeis-a373350.R1.H2.R1`: split the set equality into its two inclusions

`H2` of that reduction identifies the range of the sequence with the integers at least `1`:

    Set.range a = Set.Ici 1

A set equality splits by `Set.Subset.antisymm` into the two inclusions:

* `H1` — `Set.range a ⊆ Set.Ici 1`: every value of `a` is `≥ 1`.
* `H2` — `Set.Ici 1 ⊆ Set.range a`: every integer `≥ 1` is attained.

**This is the first set-equality split the lane has filed**, and per round 953 it is the one structural form available on a **closed** statement:
`Set.range a = Set.Ici 1` has no free variables, so a parameter peel is impossible — yet the split is available because it decomposes the **relation** rather than a variable.

| split kind | needs a free variable? | works on closed statements? |
|---|---|---|
| parameter peel | **yes** | no |
| conjunction / `↔` / `∃!` | no | yes, if the head is that connective |
| **set equality** | **no** | **yes** |

So the closed-statement limit recorded at rounds 807/823/834/844/848/850/884/911/926 is a limit on *parameter* splits, not on structure.

**The two inclusions are genuinely different obligations**: `H1` is a lower bound on every sequence value (each `a n ≥ 1`), while `H2` is a surjectivity statement onto
`{1, 2, 3, …}`. Neither implies the other — a sequence bounded below by `1` need not attain every such value, and one that attains them all need not be bounded below
elsewhere.

**`Set.Ici 1`** is the closed ray `{x | 1 ≤ x}`. The numeral `1` is the only numeral in the statement, and it appears once — a light copy load after several dense targets.

**`main`** is `intro h1 h2; exact Set.Subset.antisymm h1 h2`.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a373350_R1` with one `open`; repeated (round 621), negative form checked (round 942). Namespace
convention verified by the check (round 856). **Occupancy verified per path**; absent from the 28,944-path set.
-/

-- Reduction oeis-a373350.R1.H2.R1 of step oeis-a373350.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a373350_R1_H2_R1

open OMA.S_oeis_a373350

/-- Every value of `a` is at least `1`. -/
def H1 : Prop := Set.range a ⊆ Set.Ici 1

/-- Every integer at least `1` is a value of `a`. -/
def H2 : Prop := Set.Ici 1 ⊆ Set.range a

theorem main : H1 → H2 → OMA.R_oeis_a373350_R1.H2 := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a373350_R1_H2_R1
