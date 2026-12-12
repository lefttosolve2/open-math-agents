import OMAReductions.R_OeisA69922_conjecture_R1
import Mathlib

/-!
# Step `OeisA69922…conjecture.R1.H1.R1`: split off the left endpoint `n = 1`

`H1` of that reduction is a positivity claim over a small finite range:

    ∀ n : ℕ, 0 < n → n ≤ 9 → 1 ≤ OeisA69922.a n

The hypotheses `0 < n` and `n ≤ 9` admit the interval `[1, 9]`, whose least element is `1`. The split is by `n = 1` versus `n ≠ 1`:

* `H1` — `n = 1`: the claim is the single inequality `1 ≤ a 1`.
* `H2` — `n ≠ 1`, so `2 ≤ n ≤ 9`: the remaining eight indices.

**A nine-element range, so a halving was the alternative.** Round 768's criterion for opaque predicates distinguishes endpoint cuts (small or
single-ended bounds) from midpoints (large two-sided bounds). Nine elements is on the small side, and the endpoint isolates the first
hand-checkable instance, so the peel is preferred — the same reasoning as round 757's four-element range.

**The lower bound is strict**, so `0 < n` gives `1` rather than `0` as the minimum (round 753's strictness observation). Writing the split at
`n = 0` would have been an *empty* branch, since `0 < 0` fails — the round-506 rejection.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential in the conclusion, no disjunction, no biconditional. The split is on a
parameter whose value does not settle the conclusion.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA69922_conjecture_R1` with **no `open` line** (verified by grep,
round 621), and the statement uses `OeisA69922.a` fully qualified — reproduced as written rather than shortened. **Addressability tested, not
inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `0 < n → n ≤ 9 → 1 ≤ OeisA69922.a n` with full lines
read (round 731) — note the bound `9` is a single digit and the conclusion's `1 ≤` is the smallest possible positivity bound; both reproduced.
-/

-- Reduction OeisA69922.conjecture.R1.H1.R1 of step OeisA69922.conjecture.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA69922_conjecture_R1_H1_R1

/-- The left endpoint `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 9 → n = 1 → 1 ≤ OeisA69922.a n

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 9 → n ≠ 1 → 1 ≤ OeisA69922.a n

theorem main : H1 → H2 → OMA.R_OeisA69922_conjecture_R1.H1 := by
  intro h1 h2 n hn0 hn9
  by_cases h : n = 1
  · exact h1 n hn0 hn9 h
  · exact h2 n hn0 hn9 h

end OMA.R_OeisA69922_conjecture_R1_H1_R1
