import OMAReductions.R_OeisA238568_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA238568.conjecture_1.R1.H1.R1`: split off the least admissible `n = 2`

`H1` of that reduction is a positivity claim on a bounded range:

    ∀ n : ℕ, 1 < n → n ≤ 60 → 0 < OeisA238568.a n

Two hypotheses bound `n`: `1 < n` (strict lower) and `n ≤ 60` (upper). Their intersection is `[2, 60]`, whose least element is **`2`** — one past the strict lower bound.
The split is by `n = 2` versus `n ≠ 2`.

**Seventh instance of the strict-lower row**, bounds now `0`, `1`, `1`, `4`, `8`, `9`, `444`. Note that `1` appears **twice** — once as `0 < n` (round 898) and once
as `1 < n` (here) — and both give the same least element `2` by different routes:

| written as | reasoning | least |
|---|---|---|
| `0 < n` | strict lower `0`, so `0 + 1` | 2? no — `1` |
| `1 < n` | strict lower `1`, so `1 + 1` | **2** |

That is a point worth stating precisely: `0 < n` gives `1`, not `2`. Round 898 wrote `0 < n` and got least element `1`; this round writes `1 < n` and gets `2`. The
bounds differ by one, so the least elements differ by one — and the two constraints are *not* equivalent (`0 < n` admits `1`, `1 < n` does not).

So the "same constraint written two ways" claim from rounds 898/901/902 needs qualification: it holds for `0 < n` versus `1 ≤ n` (both admit `1`), but **not** for `0 < n`
versus `1 < n` (which differ at `n = 1`). Two pairs, one equivalent and one not — a distinction I had blurred.

**The conclusion `0 < OeisA238568.a n` is opaque positivity**, so the parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA238568.a` is written fully qualified.

**Occupancy verified per path**; absent. Third fresh family from round 901's refreshed scan.

Both branches are nonempty (`n = 2` and `n = 3`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA238568_conjecture_1_R1` with no open; namespace convention verified by the check (round 856). No
`let`, no `∀ᶠ`; verbatim copy of `1 < n → n ≤ 60 → 0 < OeisA238568.a n`.
-/

-- Reduction OeisA238568.conjecture_1.R1.H1.R1 of step OeisA238568.conjecture_1.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA238568_conjecture_1_R1_H1_R1

/-- The least admissible `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 60 → n = 2 → 0 < OeisA238568.a n

/-- The remaining range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 60 → n ≠ 2 → 0 < OeisA238568.a n

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_1_R1.H1 := by
  intro h1 h2 n h1n h60
  by_cases h : n = 2
  · exact h1 n h1n h60 h
  · exact h2 n h1n h60 h

end OMA.R_OeisA238568_conjecture_1_R1_H1_R1
