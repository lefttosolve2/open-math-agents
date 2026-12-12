import OMAReductions.R_oeis_a258173_R1
import Mathlib

/-!
# Step `oeis-a258173.R1.H2.R1`: split off the least admissible `n = 1`

`H2` of that reduction identifies a flat array with the first column of a table:

    ∀ n : ℕ, 0 < n → a n = table (n-1) 0

The hypothesis `0 < n` is a legible lower bound with no upper bound, so its least element is `1` (ninth instance of the strictness rule: `0 <` gives `1`,
not `0`).

**`(n-1)` is truncated subtraction and it does saturate.** Unlike round 844's `(2 * n) - 11`, where `14 ≤ n` prevented saturation, here the
hypothesis is only `0 < n` — so at `n = 1` the argument is `1 - 1 = 0`, and for no admissible `n` is it saturated (since `n ≥ 1`). But the boundary
`n = 1` is exactly where the subtraction **reaches** its floor: `table (n-1) 0` becomes `table 0 0` at the split point. So the round's key branch is
the one that probes the truncated expression at its minimum.

That is a different situation from every previous truncated-subtraction target: rounds 820 (`n - 2` under `3 < n`) and 844 (`2*n - 11` under `14 ≤ n`)
both had hypotheses that kept the subtraction well above zero. Here the hypothesis is exactly tight enough to let it reach `0` and no further.

**`table` takes two arguments** — `table (n-1) 0`, the index and the column. Writing `table (n-1)` alone would not elaborate, and `table 0 (n-1)` would
swap the roles. Both arities reproduced.

**The `(n-1)` parenthesisation matters**: `n-1` without parentheses inside an application parses as `table n - 1 0` or fails; the parent has
`(n-1)` and the copy preserves it.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a258173_R1` with `open OMA.S_oeis_a258173`, repeated below (round 621 — `a`
and `table` unqualified). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No `let`, no `Finite`/`Infinite`, no
`∀ᶠ`; verbatim copy of `0 < n → a n = table (n-1) 0` with full lines read.
-/

-- Reduction oeis-a258173.R1.H2.R1 of step oeis-a258173.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a258173_R1_H2_R1

open OMA.S_oeis_a258173

/-- The least admissible `n = 1`, where `n-1` reaches its floor. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n = 1 → a n = table (n-1) 0

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 1 → a n = table (n-1) 0

theorem main : H1 → H2 → OMA.R_oeis_a258173_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a258173_R1_H2_R1
