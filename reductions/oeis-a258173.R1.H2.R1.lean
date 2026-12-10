import OMAReductions.R_oeis_a258173_R1
import Mathlib

/-!
# Step `oeis-a258173.R1.H2.R1`: split off `n = 1`, where the index shift vanishes

`H2` of that reduction identifies the sequence `a` with the first column of a table, under a one-step index shift:

    ∀ n : ℕ, 0 < n → a n = table (n - 1) 0

The hypothesis `0 < n` makes `n = 1` the smallest admissible index, and at that index the shift `n - 1` is exactly `0`, so the
split is by `n = 1` versus `1 < n`:

* `H1` — `n = 1`: the shift `n - 1` evaluates to `0`, so the claim is `a 1 = table 0 0` — the **origin** of the
  correspondence, where the two sequences are compared at their initial entries. It is also the only index at which the
  truncated subtraction `n - 1` is `0`.
* `H2` — `1 < n`: the shift is at least `1`, and the claim is that the identity propagates along the whole range — the
  substantive part, where the recurrences governing `a` and `table` must be related step by step.

Splitting at `n = 1` is meaningful here in a stronger sense than a bare boundary: the expression `n - 1` **changes kind** at
that point, since `ℕ`-subtraction truncates at zero and `n = 1` is the unique index where `n - 1 = 0`. So the branch point is
marked by the statement's own arithmetic rather than chosen administratively.

**Round 696's check applied:** the conclusion is the equality `a n = table (n-1) 0`; neither branch has it among its
hypotheses (the hypotheses are `0 < n`, and in `H1` additionally `n = 1` — which does not by itself give the equality,
since it still requires relating `a 1` to `table 0 0`). So neither branch is `P → P`.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a258173_R1`; its `open OMA.S_oeis_a258173` is
repeated below (round 621 — `a` and `table` are used unqualified); both branches nonempty (round 506/620); decidable axis, no
witness (round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `0 < n → a n = table (n - 1) 0` (rounds 668–669), including the truncated `(n - 1)` and the two-argument
`table (n - 1) 0`.
-/

-- Reduction oeis-a258173.R1.H2.R1 of step oeis-a258173.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a258173_R1_H2_R1

open OMA.S_oeis_a258173

/-- The origin `n = 1`, where the shift `n - 1` is `0`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n = 1 → a n = table (n - 1) 0

/-- The range `1 < n`, where the shift is at least `1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 1 → a n = table (n - 1) 0

theorem main : H1 → H2 → OMA.R_oeis_a258173_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a258173_R1_H2_R1
