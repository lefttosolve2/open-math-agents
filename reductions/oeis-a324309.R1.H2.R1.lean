import OMAReductions.R_oeis_a324309_R1
import Mathlib

/-!
# Step `oeis-a324309.R1.H2.R1`: split off the least admissible `n = 127`

`H2` of that reduction bounds every admissible `m` below:

    ∀ n : ℕ, 126 < n → ∀ m ∈ {m : ℕ | ¬ 10 ∣ m ∧ HasDouble (m ^ n)}, (2) ≤ m

The hypothesis `126 < n` is a legible **strict** lower bound, so its floor is `126` and the least admissible `n` is **`127`**. The split is by `n = 127` versus `n ≠ 127`.

| step | value |
|---|---|
| bound floor from `126 < n` | `126` |
| filters on `n` | **none** |
| least admissible | **`127`** |

**Round 921's check passes**: the conclusion names `2`, which is not the bound value `127` — different numerals in different positions, no possible collision.

**A parenthesised numeral in the conclusion.** The statement writes `(2) ≤ m`, not `2 ≤ m`. The parentheses are semantically inert but textually present, so they were
reproduced.

> That is round 950's class again: **a variation that is semantically invisible**. Parenthesising a numeral changes nothing that Lean can see, so no check would catch its omission —
> only reading the parent's text.

**`m` is bound by the membership quantifier** (`∀ m ∈ {…}`), so it supplies no axis. The set-builder binds `m` again internally, and `m ^ n` inside `HasDouble` uses the same `m`. So
`n` is the only free variable (rounds 943/955/958/959/975).

**The member condition `¬ 10 ∣ m ∧ HasDouble (m ^ n)`** is a two-fold conjunction: a non-divisibility filter and a predicate on the `n`-th power. Both refer to `m`, one of them
also to `n`.

**`(2) ≤ m`** states a lower bound of `2` on the member — but as a *conclusion* about members of a set, not as a hypothesis. So the reduction splits the index `n` and leaves the
`∀ m ∈ …` intact in both branches.

**At `n = 127`** the branch asserts the bound for the `n = 127` case — a large exponent, but structurally the same claim.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a324309_R1` with one `open`; repeated (round 621). Namespace convention verified by the check
(round 856). **Occupancy verified per path**; absent from the 29,256-path set, and confirmed fresh against my filings at rounds 970–978.
-/

-- Reduction oeis-a324309.R1.H2.R1 of step oeis-a324309.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a324309_R1_H2_R1

open OMA.S_oeis_a324309

/-- The least admissible `n = 127`. -/
def H1 : Prop :=
  ∀ n : ℕ, 126 < n → n = 127 →
    ∀ m ∈ {m : ℕ | ¬ 10 ∣ m ∧ HasDouble (m ^ n)}, (2) ≤ m

/-- The remaining range `n ≠ 127`. -/
def H2 : Prop :=
  ∀ n : ℕ, 126 < n → n ≠ 127 →
    ∀ m ∈ {m : ℕ | ¬ 10 ∣ m ∧ HasDouble (m ^ n)}, (2) ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a324309_R1.H2 := by
  intro h1 h2 n h126
  by_cases h : n = 127
  · exact h1 n h126 h
  · exact h2 n h126 h

end OMA.R_oeis_a324309_R1_H2_R1
