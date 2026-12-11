import OMAReductions.R_OeisA255916_conjecture_1_R2
import Mathlib

/-!
# Step `OeisA255916…conjecture_1.R2.H1.R1`: split off the left endpoint `n = 0`

`H1` of that reduction is a positivity claim over a finite range:

    ∀ n : ℕ, n ≤ 40 → 0 < OeisA255916.a n

The hypothesis is a **single upper bound** `n ≤ 40` with no lower bound, so the admissible set is `[0, 40]` — a `ℕ`-interval starting at `0`.
The split is by `n = 0` versus `n ≠ 0`:

* `H1` — `n = 0`: the claim is `0 < a 0`, the value at the sequence's initial index.
* `H2` — `n ≠ 0`, so `1 ≤ n ≤ 40`: the remaining forty indices.

**The minimum is `0`, and that is only true because no lower bound is given.** Contrast the recent rounds where a strict lower bound set the
minimum:

| round | hypotheses | least admissible |
|---|---|---|
| 753 | `n ≤ 200`, `4 < n` | 5 |
| 757 | `1 ≤ n`, `n ≤ 4` | 1 |
| 755 | `0 < n`, `n ≤ 100` | 1 |
| **812** | **`n ≤ 40` only** | **0** |

So the rule "take the least element of the admissible set" is doing real work here rather than being a formality: with no lower bound the answer
is `0`, and `0` is a legitimate index for a `ℕ`-indexed sequence. A habitual "start at 1" would have produced a split with an empty lower branch
(`n = 1` leaves `n = 0` unaccounted for in `H2` and never covered by `H1` — actually it would still be sound but would leave `n = 0` in `H2`,
so the split would be fine but the *boundary claim* would be wrong).

**This is the only recent target with no lower bound at all**, so it is worth recording as the minimal case of the admissible-set rule: the
admissible set is exactly the interval the upper bound names, and its least element is `0`.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction; and the split does not settle `0 < a 0`.

Both branches are nonempty (`n = 0` and `n = 1`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA255916_conjecture_1_R2` with **no `open` line** (verified by grep,
round 621), so `OeisA255916.a` is used fully qualified — reproduced as written. **Addressability tested, not inferred**: a new parent
(round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `n ≤ 40 → 0 < OeisA255916.a n` with full lines read
(round 731).
-/

-- Reduction OeisA255916.conjecture_1.R2.H1.R1 of step OeisA255916.conjecture_1.R2.H1
-- Credit: @thread3d

namespace OMA.R_OeisA255916_conjecture_1_R2_H1_R1

/-- The left endpoint `n = 0`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 40 → n = 0 → 0 < OeisA255916.a n

/-- The remaining range `n ≠ 0`. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 40 → n ≠ 0 → 0 < OeisA255916.a n

theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_1_R2.H1 := by
  intro h1 h2 n h40
  by_cases h : n = 0
  · exact h1 n h40 h
  · exact h2 n h40 h

end OMA.R_OeisA255916_conjecture_1_R2_H1_R1
