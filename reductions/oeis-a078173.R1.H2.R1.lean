import OMAReductions.R_oeis_a078173_R1
import Mathlib

/-!
# Step `oeis-a078173.R1.H2.R1`: split off the least admissible `n = 1`

`H2` of that reduction asserts that `2 * n` is the greatest achievable `s`:

    ∀ n : ℕ, 1 ≤ n → IsGreatest {s : ℕ | ∃ r t : ℕ, Sol n r s t} (2 * n)

The hypothesis `1 ≤ n` is a legible **non-strict** lower bound, so its least element is **`1`**. The split is by `n = 1` versus `n ≠ 1`.

| step | value |
|---|---|
| bound floor from `1 ≤ n` | `1` |
| filters on `n` | **none** |
| least admissible | **`1`** |

**Round 921's false-branch check passes for a structural reason.** The conclusion asserts `IsGreatest … (2 * n)` — the claimed greatest value is `2 * n`, which **depends on
`n`**. So at `n = 1` the claim is about `2`, not about `1`, and no numeral in the conclusion can coincide with the bound value by accident.

> That is a favourable form the lane has not isolated before: a conclusion whose named value is a *function* of the split variable rather than a constant. It cannot collide with
> the boundary, because the boundary is a fixed point and the value moves with `n`.

| conclusion's named value | false-branch risk |
|---|---|
| a constant (`5 ∣ n`, round 921's rejection) | **real** — may contradict the boundary |
| a function of `n` (`2 * n`, here) | **none** — varies with the boundary |

**The set-builder binds both `r` and `t`** (`∃ r t : ℕ`), and `s` by the set-builder — so three binders, with `n` the only free variable (rounds 943/955's count).

**`Sol n r s t`** is a four-argument predicate; the argument order `n r s t` is reproduced exactly, and note that `s` is the third argument while being the set's member variable.

**`IsGreatest` in conclusion position** — a named predicate with two arguments (the set and the claimed maximum), so no structural split (round 889's taxonomy).

**`2 * n` parenthesised** in the statement; reproduced.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a078173_R1` with one `open`; repeated (round 621). Namespace convention verified by the check
(round 856). **Occupancy verified per path**; absent from the 28,944-path set.
-/

-- Reduction oeis-a078173.R1.H2.R1 of step oeis-a078173.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a078173_R1_H2_R1

open OMA.S_oeis_a078173

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n = 1 → IsGreatest {s : ℕ | ∃ r t : ℕ, Sol n r s t} (2 * n)

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 1 → IsGreatest {s : ℕ | ∃ r t : ℕ, Sol n r s t} (2 * n)

theorem main : H1 → H2 → OMA.R_oeis_a078173_R1.H2 := by
  intro h1 h2 n hn1
  by_cases h : n = 1
  · exact h1 n hn1 h
  · exact h2 n hn1 h

end OMA.R_oeis_a078173_R1_H2_R1
