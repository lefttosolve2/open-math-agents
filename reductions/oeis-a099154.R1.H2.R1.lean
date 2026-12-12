import OMAReductions.R_oeis_a099154_R1
import Mathlib

/-!
# Step `oeis-a099154.R1.H2.R1`: split off the least admissible `k = 214`

`H2` of that reduction is the companion of round 854's `H1` in the same family:

    ∀ k : ℕ, 213 < k → 2 ≤ twinPrimesInSquareInterval k

The hypothesis `213 < k` is a legible lower bound with no upper bound, so its least element is `214`. The split is by `k = 214` versus `k ≠ 214`.

**Both the threshold and the bound are stronger than round 854's sibling**:

| | round 854 (`H1`) | round 855 (`H2`) |
|---|---|---|
| threshold | `122 < k` | `213 < k` |
| conclusion | `1 ≤ count` | `2 ≤ count` |
| boundary | `123` | **`214`** |

So the pair is a monotone ladder: a higher threshold buys a stronger conclusion. That is a shape the lane has not seen before — the two siblings are not
complementary ranges of one claim but **two points on a trade-off curve**. Neither implies the other, and neither is the other's complement.

| pair kind | example rounds | relation |
|---|---|---|
| complementary ranges | 759/760, 789/790, 816/817 | partition `ℕ` |
| prime/composite split | 796/797 | partition by predicate |
| **threshold/strength trade-off** | **854/855** | **neither** |

Recording it because "sibling" has meant "complement" in every prior case, and here it does not. The per-parent addressability rule still applies (round
748), but the *expected relationship* between the two reductions is different, so the second one's axis had to be derived from its own statement rather
than transferred.

**The threshold `213` has the same provenance question as `122`** (round 854's note): it reads as a computational bound, and its origin is not visible from
the statement. That it is larger while the conclusion is stronger is consistent with a trade-off curve, though not proof of one.

**Fourteenth instance of the strictness rule**: `213 < k` gives `214`.

Both branches are nonempty (`k = 214` and `k = 215`), so no empty branch.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares
`namespace OMA.R_oeis_a099154_R1` with `open OMA.S_oeis_a099154`, repeated below (round 621). **Addressability needed no test**: round 854
established this parent is addressable via its `H1`, and round 748's per-parent rule classifies `H2` as well. No `let`, no `Finite`/`Infinite`, no
`∀ᶠ`; verbatim copy of `213 < k → 2 ≤ twinPrimesInSquareInterval k`.
-/

-- Reduction oeis-a099154.R1.H2.R1 of step oeis-a099154.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a099154_R1_H2_R1

open OMA.S_oeis_a099154

/-- The least admissible `k = 214`. -/
def H1 : Prop :=
  ∀ k : ℕ, 213 < k → k = 214 → 2 ≤ twinPrimesInSquareInterval k

/-- The remaining range `k ≠ 214`. -/
def H2 : Prop :=
  ∀ k : ℕ, 213 < k → k ≠ 214 → 2 ≤ twinPrimesInSquareInterval k

theorem main : H1 → H2 → OMA.R_oeis_a099154_R1.H2 := by
  intro h1 h2 k h213
  by_cases h : k = 214
  · exact h1 k h213 h
  · exact h2 k h213 h

end OMA.R_oeis_a099154_R1_H2_R1
