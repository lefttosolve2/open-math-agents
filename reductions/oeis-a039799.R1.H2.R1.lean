import OMAReductions.R_oeis_a039799_R1
import Mathlib

/-!
# Step `oeis-a039799.R1.H2.R1`: split off the least admissible `n = 14`

`H2` of that reduction makes `2 * n - 11` an upper bound for the whole counting set:

    ∀ n : ℕ, 14 ≤ n → ∀ m ∈ commonSumCounts n, m ≤ 2 * n - 11

The hypothesis `14 ≤ n` is a legible lower bound with no upper bound, so its least element is `14`. The split is by `n = 14` versus `n ≠ 14`.

**The sibling of round 844's `H1`, with the bound on the other side.** That round reduced `(2 * n - 11) ∈ commonSumCounts n` — a membership; this states
`m ≤ 2 * n - 11` for every `m` in the set — an upper bound. So the pair is a **membership / bound** pair rather than a complementary range pair: the same expression,
related to the same set in two different ways.

| | round 844 (`H1`) | round 874 (`H2`) |
|---|---|---|
| statement | `(2 * n - 11) ∈ commonSumCounts n` | `∀ m ∈ commonSumCounts n, m ≤ 2 * n - 11` |
| form | membership | universal bound |
| split | `n = 14` | `n = 14` |

That makes a fourth sibling-relationship kind, after complementary ranges, predicate splits, and threshold/strength trade-offs: **membership versus bound**. Like the
trade-off pair (854/855), the axis does *not* transfer as a complement — but here it does transfer as the *same* split, because both statements are bounded by the same
`14 ≤ n`. So the axis transfers even though the relationship is not complementarity.

**The truncated subtraction `2 * n - 11` is reproduced** — `(2 * n) - 11`, not `2 * (n - 11)`. Round 844 established that the two are extensionally equal on `14 ≤ n`
(since `2 * n ≥ 28`) while being different terms; the same hazard applies here.

**Occupancy confirmed zero** with round 871's instrument before writing.

Both branches are nonempty (`n = 14` and `n = 15`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a039799_R1` with `open OMA.S_oeis_a039799`, repeated below (round 621 — `commonSumCounts`
unqualified). Namespace convention verified by the check (round 856). **Addressability needed no test**: round 844 established this parent is addressable via its `H1`
(round 748's per-parent rule). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy.
-/

-- Reduction oeis-a039799.R1.H2.R1 of step oeis-a039799.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a039799_R1_H2_R1

open OMA.S_oeis_a039799

/-- The least admissible `n = 14`. -/
def H1 : Prop :=
  ∀ n : ℕ, 14 ≤ n → n = 14 → ∀ m ∈ commonSumCounts n, m ≤ 2 * n - 11

/-- The remaining range `n ≠ 14`. -/
def H2 : Prop :=
  ∀ n : ℕ, 14 ≤ n → n ≠ 14 → ∀ m ∈ commonSumCounts n, m ≤ 2 * n - 11

theorem main : H1 → H2 → OMA.R_oeis_a039799_R1.H2 := by
  intro h1 h2 n h14
  by_cases h : n = 14
  · exact h1 n h14 h
  · exact h2 n h14 h

end OMA.R_oeis_a039799_R1_H2_R1
