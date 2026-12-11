import OMAReductions.R_OeisA214497_conjecture_R1
import Mathlib

/-!
# Step `OeisA214497.conjecture.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction asserts that a sequence value is defined on a bounded range:

    ∀ n : ℕ, 0 < n → n ≤ 11 → (OeisA214497.a n).isSome

Two hypotheses bound `n`: `0 < n` (strict lower) and `n ≤ 11` (upper). Their intersection is `[1, 11]`, whose least element is **`1`** — one past the strict lower bound `0`.
The split is by `n = 1` versus `n ≠ 1`.

**Fifth predictive application of round 904's rule** — strict `0 < n` ⇒ least element `0 + 1 = 1`. Eleventh instance of the strict-lower row.

**The complement of round 889's `H2`**, partitioning at `11`:

| | round 909 (`H1`) | round 889 (`H2`) |
|---|---|---|
| range | `[1, 11]` | `(11, ∞)` |
| least admissible | **`1`** | 12 |
| conclusion | `(a n).isSome` | `(a n).isSome` |

Both branches carry the **same conclusion**, so the pair partitions the domain and asserts the same property on each half. That makes this pair the round-874 kind (membership
versus bound: same object, two relations) in its simplest form — same conclusion, complementary ranges.

**A very narrow range**: `[1, 11]` is the smallest interval in the session, so both branches are tiny. The `n = 11` upper bound is itself a low two-digit number, which makes a
transposition hazard real: `0 < n` and `n ≤ 11` could be swapped in sense (`n < 11`, `0 ≤ n`), either of which compiles and changes the range. The strictness of each bound
matters separately — the lower is strict, the upper is not.

| bound | strict? | effect on least element |
|---|---|---|
| `0 < n` | **strict** | `0 + 1 = 1` |
| `n ≤ 11` | non-strict | no effect on the minimum (it is an upper bound) |

So of the two bounds, only the strict lower one participates in the minimum — an asymmetry that holds in every two-sided case in the lane (`846`, `858`, `867`, `880`, `894`,
`895`, `896`, `897`, `898`, `901`, `902`, `903`, `904`, `905`, `906`, `907`, `908`, `909`).

**The `Option.isSome` conclusion** (round 889's form) has no connective head, so no structural split; the parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA214497.a` is written fully qualified.

**Occupancy verified per path**; absent.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA214497_conjecture_R1` (the `conjecture` form, round 889); reproduced as found. Namespace
convention verified by the check (round 856). No `let`, no `∀ᶠ`; verbatim copy of `0 < n → n ≤ 11 → (OeisA214497.a n).isSome`.
-/

-- Reduction OeisA214497.conjecture.R1.H1.R1 of step OeisA214497.conjecture.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA214497_conjecture_R1_H1_R1

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 11 → n = 1 → (OeisA214497.a n).isSome

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 11 → n ≠ 1 → (OeisA214497.a n).isSome

theorem main : H1 → H2 → OMA.R_OeisA214497_conjecture_R1.H1 := by
  intro h1 h2 n hn0 h11
  by_cases h : n = 1
  · exact h1 n hn0 h11 h
  · exact h2 n hn0 h11 h

end OMA.R_OeisA214497_conjecture_R1_H1_R1
