import OMAReductions.R_oeis_a394431_R1
import Mathlib

/-!
# Step `oeis-a394431.R1.H1.R1`: split off the least admissible `n = 9`

`H1` of that reduction identifies a maximiser at every index above `8`:

    ∀ n : ℕ, 8 < n → (n/2+1) ∈ {b | maximizer n b}

The hypothesis `8 < n` is a **legible lower bound with no upper bound**, so its least element is `9`. The split is by `n = 9` versus `n ≠ 9`.

**Round 830's legibility rule**: legible lower bound → cut at the bound, even though the other branch is the whole infinite tail. `9` is read directly
off `8 < n` with no computation — the strictness is what makes it `9` rather than `8` (rounds 753, 764, 812, 828).

**The conclusion is a membership with an opaque predicate.** `{b | maximizer n b}` is a set-builder whose predicate reveals nothing about which `b` it
admits, so the set's extension is illegible (round 686). That rules out the admissible-set rule *on `b`* — but `b` is not a free variable here, it is
supplied by the statement as `(n/2+1)`. So the only free variable is `n`, whose bound is legible, and the split follows.

This is a useful distinction: **an opaque predicate blocks axis-finding on the variables it constrains, not on variables it does not mention.** Here
`maximizer n b` mentions both `n` and `b`, but only `n` is being split, and `n`'s constraint comes from the separate hypothesis `8 < n`.

**The term `(n/2+1)` must be reproduced exactly** — natural division by `2`, then `+ 1`, with **no spaces**: `n/2+1`. Writing `n/(2+1)` would parse
differently, and `(n+1)/2` would be a different function of `n` entirely (differing at odd `n`). Both would compile against a still-plausible statement.
This is the round-763/770/829 composition hazard in arithmetic rather than in function application.

**Round 825/833's conclusion test:** the conclusion is a membership, not an equation, so the forbidden-axis issue (where the conclusion *is* the
candidate axis) does not arise. The axis `n` is a hypothesis variable.

Both branches are nonempty (`n = 9` and `n = 10`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a394431_R1` with `open OMA.S_oeis_a394431`, repeated below (round 621 —
`maximizer` unqualified). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No `let`, no `Finite`/`Infinite`, no
`∀ᶠ`; verbatim copy of `8 < n → (n/2+1) ∈ {b | maximizer n b}` with full lines read.
-/

-- Reduction oeis-a394431.R1.H1.R1 of step oeis-a394431.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a394431_R1_H1_R1

open OMA.S_oeis_a394431

/-- The least admissible `n = 9`. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → n = 9 → (n/2+1) ∈ {b | maximizer n b}

/-- The remaining range `n ≠ 9`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → n ≠ 9 → (n/2+1) ∈ {b | maximizer n b}

theorem main : H1 → H2 → OMA.R_oeis_a394431_R1.H1 := by
  intro h1 h2 n h8
  by_cases h : n = 9
  · exact h1 n h8 h
  · exact h2 n h8 h

end OMA.R_oeis_a394431_R1_H1_R1
