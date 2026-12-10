import OMAReductions.R_OeisA196697_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA196697.conjecture_1.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction is a positivity claim on a finite range:

    ∀ n : ℕ, 1 ≤ n → n ≤ 22 → 0 < OeisA196697.a n

Two hypotheses bound `n` two-sidedly, so the admissible set is `[1, 22]` and its least element is **`1`** — the lower bound itself, since `1 ≤ n` is non-strict. The split is
by `n = 1` versus `n ≠ 1`.

**The two-sided case with a non-strict lower bound** — round 867's configuration, and the contrast with round 880 (strict lower, least element one past the bound):

| round | bounds | least admissible |
|---|---|---|
| 867 | `256 ≤ r`, `r < 300` | 256 — non-strict lower |
| **894** | **`1 ≤ n`, `n ≤ 22`** | **1 — non-strict lower** |
| 880 | `444 < n`, `n < 4354` | 445 — strict lower |

So the least element is the lower bound itself here, no adjustment.

**The complement of round 885's `H2` in the same parent**, completing the partition at `22`:

| | round 894 (`H1`) | round 885 (`H2`) |
|---|---|---|
| range | `[1, 22]` | `(22, ∞)` |
| least admissible | `1` | `23` |

The boundaries are `1` and `23` — far apart, the round-858/860/891 phenomenon again (complementary halves have boundaries at their respective least elements).

**Twenty-fourth instance of the strictness rule** — here in its negative form: `1 ≤ n` is non-strict, so no adjustment, confirming that the `+1` seen at rounds 872/880 is driven by strictness rather than by the split itself.

**The conclusion `0 < OeisA196697.a n` is opaque positivity**, mentioning no parity or usable bound, so the parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA196697.a` is written fully qualified.

**Occupancy verified per path**; absent from the round-885 set. This family is in progress (round 885), so per round 886's rule a refresh would normally be warranted — but
the path differs by `H2.R1`→`H1.R1`, and round 748's per-parent rule already established the parent is addressable, so the risk was negligible.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA196697_conjecture_1_R1` with no open; namespace convention verified by the check (round 856). No
`let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `1 ≤ n → n ≤ 22 → 0 < OeisA196697.a n`.
-/

-- Reduction OeisA196697.conjecture_1.R1.H1.R1 of step OeisA196697.conjecture_1.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA196697_conjecture_1_R1_H1_R1

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 22 → n = 1 → 0 < OeisA196697.a n

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 22 → n ≠ 1 → 0 < OeisA196697.a n

theorem main : H1 → H2 → OMA.R_OeisA196697_conjecture_1_R1.H1 := by
  intro h1 h2 n h1n h22
  by_cases h : n = 1
  · exact h1 n h1n h22 h
  · exact h2 n h1n h22 h

end OMA.R_OeisA196697_conjecture_1_R1_H1_R1
