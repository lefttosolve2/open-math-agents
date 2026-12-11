import OMAReductions.R_oeis_a075855_R1
import Mathlib

/-!
# Step `oeis-a075855.R1.H2.R1`: split off the least admissible `k = 1`

`H2` of that reduction asserts a greatest length value for an even-sized construction:

    ∀ k : ℕ, 0 < k → IsGreatest (lengths (2 * k) (2 * k)) (2 * k ^ 2 - k + 1)

The hypothesis `0 < k` is a legible **strict** lower bound, so its floor is `1`, with no filter on `k`. The least admissible `k` is **`1`**, and the split is by `k = 1` versus
`k ≠ 1`.

**Round 959's shortcut applies: the conclusion's value is a function of `k`.** The claimed greatest value is `2 * k ^ 2 - k + 1`, which varies with `k`, so it cannot collide with
the boundary value `1`. No false-branch risk, and no evaluation needed.

> Second consecutive round where the conclusion's numeral is a function rather than a constant. Round 959 isolated the reason; this round it did selection work.

**The truncated subtraction `2 * k ^ 2 - k + 1` parses as `((2 * (k ^ 2)) - k) + 1`** — exponentiation binds tightest, then multiplication, then subtraction, then addition. So
the subtraction is `(2 k²) - k` and the `+ 1` is applied afterwards, **outside** the truncation.

> That is the round-839/844 composition hazard in its exact form: `2 * k ^ 2 - (k + 1)` is a different term, and both compile. Here the `+ 1` is not inside the subtraction.

**At `k = 1` the expression is `2 · 1 - 1 + 1 = 2`** — positive, so no truncation occurs at the boundary. The value is `2`, and the branch asserts that `2` is the greatest length
for the `2 × 2` case.

**`lengths (2 * k) (2 * k)`** takes two **identical** arguments — the same expression written twice, which is unusual and easy to "simplify" to one argument. Both reproduced.

**`IsGreatest` in conclusion position** — named predicate, no structural split (round 889).

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a075855_R1` with one `open`; repeated (round 621). Namespace convention verified by the check
(round 856). **Occupancy verified per path**; absent from the 28,944-path set.
-/

-- Reduction oeis-a075855.R1.H2.R1 of step oeis-a075855.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a075855_R1_H2_R1

open OMA.S_oeis_a075855

/-- The least admissible `k = 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k = 1 → IsGreatest (lengths (2 * k) (2 * k)) (2 * k ^ 2 - k + 1)

/-- The remaining range `k ≠ 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → k ≠ 1 → IsGreatest (lengths (2 * k) (2 * k)) (2 * k ^ 2 - k + 1)

theorem main : H1 → H2 → OMA.R_oeis_a075855_R1.H2 := by
  intro h1 h2 k hk0
  by_cases h : k = 1
  · exact h1 k hk0 h
  · exact h2 k hk0 h

end OMA.R_oeis_a075855_R1_H2_R1
