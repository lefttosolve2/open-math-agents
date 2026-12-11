import OMAReductions.R_oeis_a357271_R1_H3_R1
import Mathlib

/-!
# Step `oeis-a357271…R1.H3.R1.H2.R1`: split off the first of four instance-size bounds

`H2` of that reduction is a **four-fold depth-0 conjunction** of parenthesised universal statements, one per instance size:

    (∀ I : Instance 8, numStable I ≤ 268) ∧
    (∀ I : Instance 10, numStable I ≤ 1000) ∧
    (∀ I : Instance 12, numStable I ≤ 6472) ∧
    (∀ I : Instance 16, numStable I ≤ 195472)

Right-associated, this is `A ∧ (B ∧ (C ∧ D))`. The split isolates **`A`** — the `Instance 8` bound — from the remaining three.

**Four conjuncts of identical shape but for different instance sizes.** This is the first conjunction in the lane whose halves differ *only* in a type parameter and its
numeral, with no change of kind:

| conjunct | instance type | bound |
|---|---|---|
| `A` | `Instance 8` | `268` |
| `B` | `Instance 10` | `1000` |
| `C` | `Instance 12` | `6472` |
| `D` | `Instance 16` | `195472` |

So it sits at the *bottom* rung of the round-819 quality ladder (same predicate, shifted parameter) rather than the asymmetric top rung. That is worth stating honestly: the split
is legitimate and the branches are all genuine obligations, but the reduction communicates little beyond "prove them separately".

**The contrast with rounds 929–931** is the useful part: those had conjunctions whose halves differed in kind (membership vs bound, existence vs uniqueness, bound vs parity vs
cardinality). Here they differ in one index.

> A four-fold conjunction of same-shape claims is the weakest useful split: valid, non-vacuous, and nearly mechanical.

**Four distinct numerals, all load-bearing** — `8`, `268`, `10`, `1000`, `12`, `6472`, `16`, `195472` — eight numerals across four conjuncts. A transposition of any pair
compiles and states a bound for the wrong size. This is the densest numeral set in the lane after round 888's twelve-numeral closed form, but here they are **paired** across
conjuncts (`8↔268`, `10↔1000`, …), so a mis-pairing is the specific hazard.

**`Instance` is a type family indexed by `ℕ`**, so `Instance 8`, `Instance 10` etc. are different types — the four conjuncts are statements about *different* types, not about
different values of one type.

**Occupancy verified per path**; absent.

All four branches substantive — each quantifies over its own instance type.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a357271_R1_H3_R1`; the `open` set verified by grep and repeated (round 621). Namespace convention
verified by the check (round 856). No `let`, no `∀ᶠ`, no `∃` in the conclusion; verbatim copy of all four conjuncts with full lines read.
-/

-- Reduction oeis-a357271.R1.H3.R1.H2.R1 of step oeis-a357271.R1.H3.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a357271_R1_H3_R1_H2_R1

open OMA.S_oeis_a357271

/-- The `Instance 8` bound. -/
def H1 : Prop := ∀ I : Instance 8, numStable I ≤ 268

/-- The remaining three bounds, for instances 10, 12 and 16. -/
def H2 : Prop :=
  (∀ I : Instance 10, numStable I ≤ 1000) ∧
  (∀ I : Instance 12, numStable I ≤ 6472) ∧
  (∀ I : Instance 16, numStable I ≤ 195472)

theorem main : H1 → H2 → OMA.R_oeis_a357271_R1_H3_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2.1, h2.2.1, h2.2.2⟩

end OMA.R_oeis_a357271_R1_H3_R1_H2_R1
