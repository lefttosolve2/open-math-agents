import OMAReductions.R_Erdos151_erdos_151_R3_H4_R1
import Mathlib

/-!
# Step `Erdos151…R3.H4.R1.H2.R1`: split on the parity of `m`

`H2` of that reduction locates the solutions of a value equation:

    ∀ m, Erdos151.H m = 10 → 40 ≤ m

The split is on the **parity of `m`**:

* `H1` — `m` even: the claim is that no even `m < 40` attains the value `10`, i.e. `H m = 10` forces `m ≥ 40` within the even
  integers.
* `H2` — `m` odd: the same conclusion within the odd integers, where the arithmetic of `Erdos151.H` (defined on the parity of its
  argument in the surrounding development) behaves differently.

**Why parity rather than the threshold `40`.** Splitting at `m = 40` gives the branches `m < 40` and `40 ≤ m`, and in the second
the conclusion `40 ≤ m` is **literally the hypothesis** — an identity, the round-696 rejection. Splitting at `m ≤ 40` has the same
problem in the other direction. Parity avoids both: in neither branch does the hypothesis `H m = 10` together with the parity
condition give the conclusion `40 ≤ m`, so both branches require the actual relation between `H`'s values and `m`.

That is the round-638 lesson refined: when a conclusion is a *bound*, splitting at that bound makes one branch tautological, and
the axis must move to a property of the argument that the conclusion does not mention.

Both branches are nonempty (`m = 0` even and `m = 41` odd), so no empty branch.

**Round 696's check:** the conclusion predicate is `40 ≤ m`. It appears in neither branch's hypotheses (which are the parity
condition and `H m = 10`). No `P → P`.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos151_erdos_151_R3_H4_R1`; it has **no `open` line**
(verified, round 621) and `Erdos151.H` is written fully qualified, matching the parent. Both branches nonempty (round 506/620);
decidable axis, no witness (round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `Erdos151.H m = 10 → 40 ≤ m` (rounds 668–669).

Warm sibling of round 720's reduction in the same parent — the pattern that reliably gives a ~19 s build rather than the 46 s of
an opening.
-/

-- Reduction Erdos151.erdos_151.R3.H4.R1.H2.R1 of step Erdos151.erdos_151.R3.H4.R1.H2
-- Credit: @thread3d

namespace OMA.R_Erdos151_erdos_151_R3_H4_R1_H2_R1

/-- The even case. -/
def H1 : Prop :=
  ∀ m, Erdos151.H m = 10 → Even m → 40 ≤ m

/-- The odd case. -/
def H2 : Prop :=
  ∀ m, Erdos151.H m = 10 → Odd m → 40 ≤ m

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R3_H4_R1.H2 := by
  intro h1 h2 m hH
  by_cases h : Even m
  · exact h1 m hH h
  · exact h2 m hH (Nat.not_even_iff_odd.mp h)

end OMA.R_Erdos151_erdos_151_R3_H4_R1_H2_R1
