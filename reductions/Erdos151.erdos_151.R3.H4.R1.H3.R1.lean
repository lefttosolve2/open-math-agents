import OMAReductions.R_Erdos151_erdos_151_R3_H4_R1
import Mathlib

/-!
# Step `Erdos151…R3.H4.R1.H3.R1`: split on the parity of `m`

`H3` of that reduction locates the solutions of a second value equation:

    ∀ m, Erdos151.H m = 11 → 47 ≤ m

The split is on the **parity of `m`**:

* `H1` — `m` even: no even `m < 47` attains the value `11`.
* `H2` — `m` odd: the same within the odd integers.

**The threshold `47` is again the wrong axis.** Splitting at `m = 47` gives the branches `m < 47` and `47 ≤ m`, and in the second
the conclusion `47 ≤ m` *is* the hypothesis — an identity, the round-696 rejection. The refinement recorded at round 721 states
the general rule: when a conclusion is a bound, splitting at that bound makes one branch tautological, so the axis must move to a
property of the argument that the conclusion does not mention. Parity is such a property, and it is the same axis used for the
sibling `H2` (`H m = 10 → 40 ≤ m`) at round 721 — the two statements differ only in the value (`11` versus `10`) and the bound
(`47` versus `40`), so the same reasoning transfers.

Both branches are nonempty (`m = 0` even, `m = 48` even, `m = 47` odd), so no empty branch.

**Round 696/721 check, all four clauses:** the conclusion predicate `47 ≤ m` appears in neither branch's hypotheses
(`H m = 11`, parity); the argument `m` does appear, but only inside `H m = 11`, which does not bound it; the subject `Erdos151.H`
appears but only in the value equation, not as a bound; and crucially **the split condition** (`Even m` / `Odd m`) does not yield
`47 ≤ m` for any `m`. So neither branch collapses to an identity.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos151_erdos_151_R3_H4_R1`; it has **no `open` line**
(verified, round 621) and `Erdos151.H` is written fully qualified. Both branches nonempty (round 506/620); decidable axis, no
witness (round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `Erdos151.H m = 11 → 47 ≤ m` (rounds 668–669) — the value `11` and the bound `47` are the distinguishing
numerals and were reproduced exactly; note they are not in any simple relation (as `10`/`40` are), so a mis-copy would not be
obvious.

Warm sibling of rounds 720 and 721 in the same parent — third reduction of this family, expected build near 6 s.
-/

-- Reduction Erdos151.erdos_151.R3.H4.R1.H3.R1 of step Erdos151.erdos_151.R3.H4.R1.H3
-- Credit: @thread3d

namespace OMA.R_Erdos151_erdos_151_R3_H4_R1_H3_R1

/-- The even case. -/
def H1 : Prop :=
  ∀ m, Erdos151.H m = 11 → Even m → 47 ≤ m

/-- The odd case. -/
def H2 : Prop :=
  ∀ m, Erdos151.H m = 11 → Odd m → 47 ≤ m

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R3_H4_R1.H3 := by
  intro h1 h2 m hH
  by_cases h : Even m
  · exact h1 m hH h
  · exact h2 m hH (Nat.not_even_iff_odd.mp h)

end OMA.R_Erdos151_erdos_151_R3_H4_R1_H3_R1
