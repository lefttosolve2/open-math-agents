import OMAReductions.R_oeis_a374645_R1
import Mathlib

/-!
# Step `oeis-a374645.R1.H1.R1`: split off `i = 1`, the least admissible index

`H1` of that reduction is injectivity of the sequence at positive indices:

    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j

The hypotheses make `1` the least admissible value for `i`. The split is by `i = 1` versus `i ≠ 1`.

**The fifth family with this shape** — after `a360519` (774), `a338059` (833), `a339607` (unaddressable, 835), and `a367750` (835). All distinct
sequences. The axis transfers unchanged: index `1` is the only value whose attainment in the domain is guaranteed, so it isolates the weakest instance
of "no value is attained twice."

**The multi-axis property keeps collision risk low.** Injectivity admits splits on `i = 1`, on `j = 1`, or on `i ≤ j` — all sound — so unlike the
`Set.BijOn` / `Function.Bijective` shapes (two collisions in rounds 805 and 834) concurrent agents can diverge. Five attempts, zero collisions.

**The conclusion is `i = j`, so the split must avoid it** (round 833's correction): splitting on `i = 1` leaves `j` free, so the branch's conclusion
becomes `1 = j`, not settled by `1 ≤ j`.

**Eighth instance of branch-local redundancy**: `1 ≤ i` is implied by `i = 1` in `H1`, not by `i ≠ 1` in `H2`, so it is carried through both.

Both branches are nonempty (`i = 1` with `j = 1`; `i = 2` with `j = 2`), so no empty branch.

**Rules checked before writing:** parent wrapped in outer parentheses; `namespace OMA.R_oeis_a374645_R1` with `open OMA.S_oeis_a374645` repeated
(round 621); addressability **tested**, not inferred — a new parent (round 748's per-parent rule), since round 835's success on `a367750` says nothing
about this one (round 803). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `1 ≤ i → 1 ≤ j → a i = a j → i = j`.
-/

-- Reduction oeis-a374645.R1.H1.R1 of step oeis-a374645.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a374645_R1_H1_R1

open OMA.S_oeis_a374645

/-- The least admissible `i = 1`, where the conclusion becomes `1 = j`. -/
def H1 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = 1 → i = j

/-- The remaining indices `i ≥ 2`. -/
def H2 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i ≠ 1 → i = j

theorem main : H1 → H2 → OMA.R_oeis_a374645_R1.H1 := by
  intro h1 h2 i j hi hj heq
  by_cases h : i = 1
  · exact h1 i j hi hj heq h
  · exact h2 i j hi hj heq h

end OMA.R_oeis_a374645_R1_H1_R1
