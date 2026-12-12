import OMAReductions.R_Erdos151_erdos_151_R3_H4_R1
import Mathlib

/-!
# Step `Erdos151…R3.H4.R1.H1.R1`: split off the boundary index `m = 28`

`H1` of that reduction bounds an Erdős 151 quantity from below from index 28:

    ∀ m, 28 ≤ m → 8 ≤ Erdos151.H m

The hypothesis `28 ≤ m` makes `m = 28` the smallest admissible index, so the split is by `m = 28` versus `28 < m`:

* `H1` — `m = 28`: the claim is the single concrete inequality `8 ≤ Erdos151.H 28` — one fact about a specific value of the
  function.
* `H2` — `28 < m`: the general range, where the bound must hold for every admissible `m` — the substantive claim, and the one in
  which the definition of `Erdos151.H` is actually used.

`m = 28` is the boundary of the admissible set, the one index a uniform-in-`m` argument need not cover. The conclusion is a
single inequality with no existential, so the glue is a plain `by_cases`.

**Round 696's check:** the conclusion predicate is `8 ≤ Erdos151.H m`. Neither branch's hypotheses mention `Erdos151.H` (they are
`28 ≤ m`, plus `m = 28` in `H1`) — the round-705 strongest case (conclusion absent together with its subject). No `P → P`.

Both branches are nonempty (`m = 28` and `m = 29`), so no empty branch; neither is an identity (round 638).

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos151_erdos_151_R3_H4_R1`; it has **no `open` line** — a
fact verified rather than assumed (round 621), since a missing `open` would have surfaced as an unknown identifier rather than a
silent change. `Erdos151.H` is written fully qualified below, matching the parent. Both branches nonempty (round 506/620);
decidable axis, no witness (round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `28 ≤ m → 8 ≤ Erdos151.H m` (rounds 668–669) — note the hypothesis is `≤` while the conclusion is the
reverse direction on a different argument, so both the numerals and the two inequality directions were reproduced with care.

**Availability** from round 718's fresh occupancy lists (27,618 merged / 340 open); addressability left to `oma.sh check`
(rounds 700, 716).
-/

-- Reduction Erdos151.erdos_151.R3.H4.R1.H1.R1 of step Erdos151.erdos_151.R3.H4.R1.H1
-- Credit: @thread3d

namespace OMA.R_Erdos151_erdos_151_R3_H4_R1_H1_R1

/-- The boundary index `m = 28`. -/
def H1 : Prop :=
  ∀ m, 28 ≤ m → m = 28 → 8 ≤ Erdos151.H m

/-- The general range `28 < m`. -/
def H2 : Prop :=
  ∀ m, 28 ≤ m → m ≠ 28 → 8 ≤ Erdos151.H m

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R3_H4_R1.H1 := by
  intro h1 h2 m hm
  by_cases h : m = 28
  · exact h1 m hm h
  · exact h2 m hm h

end OMA.R_Erdos151_erdos_151_R3_H4_R1_H1_R1
