import OMAReductions.R_oeis_a380414_R1
import Mathlib

/-!
# Step `oeis-a380414.R1.H2.R1`: split off the least admissible `n = 1110`

`H2` of that reduction asserts that the sequence is constant from `1110` onward:

    ∀ n : ℕ, 1110 ≤ n → a n = 4

The hypothesis `1110 ≤ n` is a **legible lower bound with no upper bound**, so its least element is **`1110`** exactly. The split is by `n = 1110`
versus `n ≠ 1110`.

**Round 830's rule applies: legible lower bound → split at the bound.** That round settled the tie-break between the admissible-set rule (cut at the
least admissible value) and round 769's criterion (make one branch finite):

| situation | rule | cut |
|---|---|---|
| legible lower bound, no upper | **admissible-set least element** | **at the bound** |
| opaque predicate, unbounded | make one branch finite | interior |

Here the bound is explicit and names its least element, so the split is at `1110` — a single point, with the other branch unbounded. That is correct
under the legibility discriminator, even though it leaves the `n ≠ 1110` branch as the whole infinite tail.

**This is the first target where the least admissible value is a four-digit numeral.** All the lane's previous boundaries were small (`0`, `1`, `4`,
`5`, `11`, `53`, `55`, `79`, `373`). `1110` is the largest, and it comes from the statement rather than from any computation — which is exactly what
makes the legible-bound case easy: the least element is *read off*, not derived.

**The conclusion `a n = 4` is an equation to a small numeral**, so the `n = 1110` branch asserts `a 1110 = 4` — a single evaluation. No conjunction,
no existential, so none of the structural split kinds applies and the parameter split is the only option.

**Round 825's conclusion test:** `a n = 4` mentions no parity, no primality, no bound usable as a split condition — so no axis is blocked and none is
suggested. The parameter split on `n` is the only available decomposition.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, and the split does not settle `a 1110 = 4`.

Both branches are nonempty (`n = 1110` and `n = 1111`), so no empty branch.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct; the decomposition splits inside it. Parent
declares `namespace OMA.R_oeis_a380414_R1` with `open OMA.S_oeis_a380414`, repeated below (round 621 — `a` unqualified). **Addressability tested, not
inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `1110 ≤ n → a n = 4` with full lines read (round 731) — the
four-digit numeral `1110` was copied character by character, which is the largest single numeral the lane has used as a boundary.
-/

-- Reduction oeis-a380414.R1.H2.R1 of step oeis-a380414.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a380414_R1_H2_R1

open OMA.S_oeis_a380414

/-- The least admissible `n = 1110`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1110 ≤ n → n = 1110 → a n = 4

/-- The remaining tail `n ≠ 1110`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1110 ≤ n → n ≠ 1110 → a n = 4

theorem main : H1 → H2 → OMA.R_oeis_a380414_R1.H2 := by
  intro h1 h2 n h1110
  by_cases h : n = 1110
  · exact h1 n h1110 h
  · exact h2 n h1110 h

end OMA.R_oeis_a380414_R1_H2_R1
