import OMAReductions.R_oeis_a367750_R1
import Mathlib

/-!
# Step `oeis-a367750.R1.H1.R1`: split off `n = 1`, the least admissible index

`H1` of that reduction is injectivity of the sequence at positive indices:

    ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m

The hypotheses make `1` the least admissible value for `n`. The split is by `n = 1` versus `n ≠ 1`.

**The fourth family with this statement shape** — after `oeis-a360519` (round 774), `oeis-a338059` (round 833), and the unaddressable
`oeis-a339607` (this round's first attempt). All distinct sequences, so distinct theorems; the content check passes on namespace and predicate.

**Collision risk tracks the number of valid decompositions, not shape familiarity.** Injectivity admits splits on `n = 1`, on `m = 1`, or on `n ≤ m`,
all sound — so unlike the `Set.BijOn` / `Function.Bijective` shapes (rounds 805, 834, both lost to convergent collisions), concurrent agents can diverge.

**The conclusion is `n = m`, so the split must avoid it** (round 833's correction): splitting on `n = 1` leaves `m` free, so the branch's conclusion
becomes `1 = m`, not settled by `1 ≤ m`.

**Eighth instance of branch-local redundancy**: `1 ≤ n` is implied by `n = 1` in `H1`, not by `n ≠ 1` in `H2`.

**Rules checked:** parent wrapped in outer parentheses; `namespace OMA.R_oeis_a367750_R1` with `open OMA.S_oeis_a367750` repeated; addressability
tested per round 748's per-parent rule (a different parent from `oeis-a339607`). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy.
-/

-- Reduction oeis-a367750.R1.H1.R1 of step oeis-a367750.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a367750_R1_H1_R1

open OMA.S_oeis_a367750

/-- The least admissible `n = 1`, where the conclusion becomes `1 = m`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = 1 → n = m

/-- The remaining indices `n ≥ 2`. -/
def H2 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n ≠ 1 → n = m

theorem main : H1 → H2 → OMA.R_oeis_a367750_R1.H1 := by
  intro h1 h2 n m hn hm heq
  by_cases h : n = 1
  · exact h1 n m hn hm heq h
  · exact h2 n m hn hm heq h

end OMA.R_oeis_a367750_R1_H1_R1
