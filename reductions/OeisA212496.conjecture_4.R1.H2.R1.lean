import OMAReductions.R_OeisA212496_conjecture_4_R1
import Mathlib

/-!
# Step `OeisA212496.conjecture_4.R1.H2.R1`: split off the least admissible `n = 81`

`H2` of that reduction is a negativity claim on a tail:

    ∀ n : ℕ, 80 < n → OeisA212496.b n < 0

The hypothesis `80 < n` is a legible lower bound with no upper bound, so its least element is `81`. The split is by `n = 81` versus `n ≠ 81`.

**A near-miss pair with round 886, in the same family.** That round reduced `OeisA212496.conjecture_1.R1.H2`, which is

    ∀ n : ℕ, 80 < n → 0 < OeisA212496.a n

— the **same threshold `80`**, but function **`a`** and conclusion **`0 < a n`**. This one has function **`b`** and conclusion **`b n < 0`**. So two of the three
distinguishing features differ while the threshold is identical:

| | round 886 | round 890 |
|---|---|---|
| file | `conjecture_1` | `conjecture_4` |
| function | `a` | **`b`** |
| conclusion | `0 < a n` | **`b n < 0`** |
| threshold | `80 < n` | `80 < n` |

**`0 < a n` and `b n < 0` are not the same claim under a change of name** — one asserts positivity of `a`, the other negativity of `b`. And the `< 0` comparison
requires `b n` to be in an ordered type with negative elements, i.e. `ℤ` or `ℚ` rather than `ℕ`, so the two statements live over different codomains. The identical
threshold makes them *look* like the same theorem with a substituted symbol, which is exactly the misreading to avoid.

That is the closest near-miss pair the lane has produced — closer than rounds 882/883 (which differed only in a constant, but had identical codomains) because here the
codomain itself differs.

**Twenty-first instance of the strictness rule**: `80 < n` gives `81`.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA212496.b` is written fully qualified. Note the function name `b` versus round 886's `a` —
a single character, and the only indication of which sequence is meant.

**Occupancy verified per path**; absent. This family *is* in progress (round 886), so per round 886's refined rule the one-round-stale set would not normally suffice —
but the path differs by both `conjecture_1`→`conjecture_4` and `a`→`b`, so the risk was negligible. Recording that I reasoned about the staleness rather than
defaulting to "untouched family".

Both branches are nonempty (`n = 81` and `n = 82`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA212496_conjecture_4_R1` with no open; namespace convention verified by the check (round 856).
**Addressability tested, not inferred**: a different parent from round 886's, so round 748's per-parent rule gives nothing. No `let`, no `Finite`/`Infinite`, no
`∀ᶠ`; verbatim copy of `80 < n → OeisA212496.b n < 0`.
-/

-- Reduction OeisA212496.conjecture_4.R1.H2.R1 of step OeisA212496.conjecture_4.R1.H2
-- Credit: @thread3d

namespace OMA.R_OeisA212496_conjecture_4_R1_H2_R1

/-- The least admissible `n = 81`. -/
def H1 : Prop :=
  ∀ n : ℕ, 80 < n → n = 81 → OeisA212496.b n < 0

/-- The remaining tail `n ≠ 81`. -/
def H2 : Prop :=
  ∀ n : ℕ, 80 < n → n ≠ 81 → OeisA212496.b n < 0

theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_4_R1.H2 := by
  intro h1 h2 n h80
  by_cases h : n = 81
  · exact h1 n h80 h
  · exact h2 n h80 h

end OMA.R_OeisA212496_conjecture_4_R1_H2_R1
