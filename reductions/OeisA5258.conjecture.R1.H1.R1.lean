import OMAReductions.R_OeisA5258_conjecture_R1
import Mathlib

/-!
# Step `OeisA5258.conjecture.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction asserts irreducibility of an Apéry polynomial at prime-shifted indices:

    ∀ n : ℕ, 1 ≤ n → (n + 1).Prime → Irreducible (OeisA5258.aperyPoly n)

The hypothesis `1 ≤ n` is a legible lower bound, non-strict, so its least element is **`1`**. The split is by `n = 1` versus `n ≠ 1`.

**Round 869's check passes, and this time it needed a computation.** The conclusion names no value equal to the bound, so the false-branch risk does not arise. But
there is a second check specific to this statement: the **filtering hypothesis** `(n + 1).Prime` must be satisfied at the boundary, or the branch is vacuous. At
`n = 1`, `n + 1 = 2`, which is prime — so the branch is inhabited.

| check | applies? | result |
|---|---|---|
| conclusion's named values inside the admissible set (869) | no named value | n/a |
| **filtering hypothesis satisfied at the boundary** | **yes** | **`1 + 1 = 2` is prime ✓** |

So the admissible set is `{n | n ≥ 1 ∧ (n+1) prime}`, and its least element is `1` because `1` survives the prime filter. That is the round-872/882/895 configuration —
bound plus a predicate to check — but here the predicate is `Prime` rather than parity, and the boundary happens to pass.

**A filter that could have failed.** Had the hypothesis been `(n + 1).Prime` with a different offset — say `(n + 2).Prime` — then `n = 1` would give `3`, still prime, but
`(n + 1).Even` at `n = 1` would fail and force `n = 2`. So the adjustment depends on **which predicate** is filtering, not merely that one is present. The row now has
three predicate kinds:

| filter | boundary adjustment | round |
|---|---|---|
| `Even k` | `+1` (1 is odd) | 882 |
| `¬ IsSquare n` | `+2` (1 is a square) | 856 |
| **`(n+1).Prime`** | **`0`** (2 is prime) | **899** |

The `¬ IsSquare` case needed `+2` because both `1` and `2`... actually `2` is not a square, so `+2` there came from `1` being excluded and the least non-square
positive being `2` rather than `1+1=2`. Worth noting the adjustment is not always `+1`.

**`Irreducible (OeisA5258.aperyPoly n)`** — the conclusion is a named predicate applied to a function of `n`, so no connective at the head and no structural split
(round 889's taxonomy). The parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA5258.aperyPoly` is written fully qualified.

**Occupancy verified per path**; absent. New family — no in-progress staleness concern.

Both branches are nonempty (`n = 1` and `n = 2`, since `3` is prime).

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA5258_conjecture_R1` with no open; namespace convention verified by the check (round 856). No
`let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `1 ≤ n → (n + 1).Prime → Irreducible (OeisA5258.aperyPoly n)`.
-/

-- Reduction OeisA5258.conjecture.R1.H1.R1 of step OeisA5258.conjecture.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA5258_conjecture_R1_H1_R1

/-- The least admissible `n = 1`, where `n + 1 = 2` is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n + 1).Prime → n = 1 → Irreducible (OeisA5258.aperyPoly n)

/-- The remaining admissible indices `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n + 1).Prime → n ≠ 1 → Irreducible (OeisA5258.aperyPoly n)

theorem main : H1 → H2 → OMA.R_OeisA5258_conjecture_R1.H1 := by
  intro h1 h2 n h1n hp
  by_cases h : n = 1
  · exact h1 n h1n hp h
  · exact h2 n h1n hp h

end OMA.R_OeisA5258_conjecture_R1_H1_R1
