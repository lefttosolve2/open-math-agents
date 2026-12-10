import OMAReductions.R_oeis_a370740_R1
import Mathlib

/-!
# Step `oeis-a370740.R1.H4.R1`: split off the least admissible `i = 1`

`H4` of that reduction asserts monotonicity of `a` across pure prime powers of one base:

    ∀ p : ℕ, p.Prime → ∀ i j e f : ℕ, 1 ≤ i → i < j → 1 ≤ e → 1 ≤ f →
      a i = p ^ e → a j = p ^ f → a i < a j

Five hypotheses restrict the indices, but **none of them filters `i` itself**:

| constraint | on | form | effect on least `i` |
|---|---|---|---|
| `1 ≤ i` | `i` | lower bound | floor at `1` |
| `i < j` | `i`, `j` | relative | none for `i` |
| `1 ≤ e`, `1 ≤ f` | `e`, `f` | lower bounds | none for `i` |
| `a i = p ^ e` | `i` | **equation** | does not reject a value of `i` |
| `p.Prime` | `p` | filter | none for `i` |

So the least admissible `i` is **`1`** — the bound itself with **no filter adjustment**. The split is by `i = 1` versus `i ≠ 1`.

**The adjustment is zero here, and that is the interesting part.** Every recent round has had a filter pushing the boundary past the bound:

| round | bound floor | filter | least |
|---|---|---|---|
| 922 | 1 | `(a i).Prime` | 2 |
| 923 | 1 | `IsPrimorial (a i)` | 1 |
| **924** | **1** | **none on `i`** | **1** |

So the table's zero-adjustment row is not only the non-strict-bound cases (rounds 894/901/905): it also arises when the bound is **strict** but no filter applies to the
split variable. The rule remains "take the bound, advance past every value the filters reject" — with zero rejections here.

> A strict bound implies an adjustment only if something rejects the floor value. `0 < i` gives `1`; whether the answer is `1` or more depends entirely on the filters.

That is a cleaner statement than round 904's, which associated `+1` with strictness as such. Strictness sets the floor; filters move it.

**An equation `a i = p ^ e` is not a filter.** It constrains `i` *given* `p` and `e`, but it does not exclude any value of `i` a priori — unlike `(a i).Prime`, which is a
predicate on `i` alone. So it cannot move the boundary. Contrast round 863, where an equation hypothesis (`n.primeFactors.card = 8`) supplied no axis for the same reason.

**`i < j` is relative**, so `j` has no absolute floor (round 917's obstruction). `i` is the only candidate among the indices; `e` and `f` have floors but no role in the
conclusion.

**The conclusion `a i < a j`** is a relation, so no structural split (round 889).

**The parent declares `open OMA.S_oeis_a370740`**; repeated below (round 621).

**Occupancy verified per path** against the freshly-refreshed 28,892-path set — this parent's `H2` (round 923) and `H3` (round 919) are both now correctly present, and `H4`
is absent.

Both branches genuine: `i = 1` requires some `p, e` with `a 1 = p ^ e`; if no such pair exists the branch is vacuous, but the split is formally valid and the `i ≠ 1` branch
is certainly nonempty. **Flagging this rather than asserting inhabitation**, per round 918's lesson.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses. Parent declares `namespace OMA.R_oeis_a370740_R1`; namespace convention verified by the
check (round 856). No `let`, no `∀ᶠ`; verbatim copy of the eight-hypothesis chain.
-/

-- Reduction oeis-a370740.R1.H4.R1 of step oeis-a370740.R1.H4
-- Credit: @thread3d

namespace OMA.R_oeis_a370740_R1_H4_R1

open OMA.S_oeis_a370740

/-- The least admissible `i = 1` — no filter rejects it. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ i j e f : ℕ, 1 ≤ i → i < j → 1 ≤ e → 1 ≤ f →
    a i = p ^ e → a j = p ^ f → i = 1 → a i < a j

/-- The remaining range `i ≠ 1`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ i j e f : ℕ, 1 ≤ i → i < j → 1 ≤ e → 1 ≤ f →
    a i = p ^ e → a j = p ^ f → i ≠ 1 → a i < a j

theorem main : H1 → H2 → OMA.R_oeis_a370740_R1.H4 := by
  intro h1 h2 p hp i j e f h1i hij h1e h1f hai haj
  by_cases h : i = 1
  · exact h1 p hp i j e f h1i hij h1e h1f hai haj h
  · exact h2 p hp i j e f h1i hij h1e h1f hai haj h

end OMA.R_oeis_a370740_R1_H4_R1
