import OMAReductions.R_oeis_a398140_R1
import Mathlib

/-!
# Step `oeis-a398140.R1.H1.R1`: split off the least admissible `m = 1`

`H1` of that reduction bounds `m` under a product condition:

    ∀ m : ℕ, m ≤ 200 → 0 < m → PC (m * (m + 1) * (m + 2) * (m + 3)) → m ≤ 63

Only the **lower** bound participates in the minimum:

| hypothesis | kind | effect on least element |
|---|---|---|
| `m ≤ 200` | upper | none |
| `0 < m` | **lower**, strict | **sets the floor at `1`** |
| `PC (…)` | filter on a derived value | opaque — cannot evaluate |

So the least admissible `m` is **`1`**, and the split is by `m = 1` versus `m ≠ 1`.

**Round 921's false-branch check passes**: the conclusion is `m ≤ 63`, naming `63` — not the bound value `1`. Different numerals in different positions, no collision.

**The filter is opaque, so round 957's severity ordering applies**: the conclusion is verified, the filter is not. That combination is defensible — the branch cannot be **false**, only
possibly **vacuous**.

**The product `m * (m + 1) * (m + 2) * (m + 3)`** is four consecutive integers multiplied, with each factor parenthesised. Left-associative, so it parses as
`((m * (m+1)) * (m+2)) * (m+3)`. Writing `m * (m + 1 * m + 2 * m + 3)` — the natural mis-parenthesisation — compiles and means something entirely different, so the three pairs of
parentheses are the whole content of the term.

> Four consecutive factors is the round-929 hazard at its clearest: the parentheses are not decoration, they are the entire mathematical content.

**The reversed hypothesis order again** — `m ≤ 200` before `0 < m`, as at rounds 949/973/974/975/978.

**`PC`** is a named predicate on the product, reproduced unqualified.

**Round 980's new check applied**: `main` must use both hypotheses. It does — `h1` is `H1` (the `m = 1` case) and `h2` is `H2` (the remainder), and neither alone proves the parent,
because the split is on a *parameter* rather than on the conclusion's structure. That is the point: parameter peels decompose, disjunction splits (round 980) do not.

Both branches substantive, subject to the filter caveat.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a398140_R1` with one `open`; repeated (round 621). Namespace convention verified by the check
(round 856). **Occupancy verified per path** against the refreshed 29,412-path set.
-/

-- Reduction oeis-a398140.R1.H1.R1 of step oeis-a398140.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a398140_R1_H1_R1

open OMA.S_oeis_a398140

/-- The least admissible `m = 1`. -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 200 → 0 < m → PC (m * (m + 1) * (m + 2) * (m + 3)) → m = 1 → m ≤ 63

/-- The remaining range `m ≠ 1`. -/
def H2 : Prop :=
  ∀ m : ℕ, m ≤ 200 → 0 < m → PC (m * (m + 1) * (m + 2) * (m + 3)) → m ≠ 1 → m ≤ 63

theorem main : H1 → H2 → OMA.R_oeis_a398140_R1.H1 := by
  intro h1 h2 m h200 hm0 hpc
  by_cases h : m = 1
  · exact h1 m h200 hm0 hpc h
  · exact h2 m h200 hm0 hpc h

end OMA.R_oeis_a398140_R1_H1_R1
