import OMAReductions.R_oeis_a113547_R1
import Mathlib

/-!
# Step `oeis-a113547.R1.H2.R1`: split off the closed form's base case `n = 4`

`H2` of that reduction gives a **closed form** for the fourth column of a table:

    ∀ n : ℕ, 4 ≤ n → T n 4 = 2 ^ (n - 4) + 3 ^ (n - 3) + 4 ^ (n - 4)

The hypothesis `4 ≤ n` is a legible lower bound, whose least element is `4`. The split is by `n = 4` versus `n ≠ 4`.

**The hypothesis is exactly the tightest the three lags require.** The exponents are `n - 4`, `n - 3`, `n - 4` — maximum lag `4` — so the smallest `n` keeping all
three non-negative is `4`, and `4 ≤ n` says precisely that. No slack. That is the round-849/848b configuration (exact bound) with **three** exponent subtractions.

| round | lags | hypothesis | slack |
|---|---|---|---|
| 848b | 1, 2 | `2 < n` | exact |
| 849 | 5, 10 | `10 ≤ n` | exact |
| **881** | **3, 4, 4** | **`4 ≤ n`** | **exact** |

**At the boundary two exponents reach zero and one reaches one.** `n = 4` gives `n - 4 = 0` and `n - 3 = 1`, so the branch asserts
`T 4 4 = 2^0 + 3^1 + 4^0 = 1 + 3 + 1 = 5` — a specific numeral. So the branch is the round-862 kind: the quantities evaluate at the boundary. But note that only
**two** of the three subtractions hit their floor; `n - 3` does not, because its lag is smaller. That asymmetry within one expression is worth recording: a
"boundary reaches the floor" claim must be made **per term**, not per statement.

**Three exponents, two of them identical (`n - 4`), one different (`n - 3`).** The repeated `n - 4` in the first and third terms, with `n - 3` in the middle, is the
easiest kind of transposition to miss — writing `n - 4` in all three compiles and states a different identity.

**The bases `2`, `3`, `4` ascend while the exponents are `n-4`, `n-3`, `n-4`** — so there is no simple pattern binding base to exponent, and each pair must be read
positionally.

**Occupancy verified per path**: absent from the 28,705-path set. Fifth consecutive round.

Both branches are nonempty (`n = 4` and `n = 5`), so no empty branch.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares `namespace OMA.R_oeis_a113547_R1` with
`open OMA.S_oeis_a113547`, repeated below (round 621 — `T` unqualified). Namespace convention verified by the check (round 856). **Addressability tested, not
inferred**: a new parent (round 748's per-parent rule) — different from the `oeis-a113547.R1.H1` node worked at round 772. No `let`, no `Finite`/`Infinite`, no `∀ᶠ`;
verbatim copy.
-/

-- Reduction oeis-a113547.R1.H2.R1 of step oeis-a113547.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a113547_R1_H2_R1

open OMA.S_oeis_a113547

/-- The closed form's base case `n = 4`, where two exponents reach zero. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n = 4 → T n 4 = 2 ^ (n - 4) + 3 ^ (n - 3) + 4 ^ (n - 4)

/-- The remaining range `n ≠ 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≠ 4 → T n 4 = 2 ^ (n - 4) + 3 ^ (n - 3) + 4 ^ (n - 4)

theorem main : H1 → H2 → OMA.R_oeis_a113547_R1.H2 := by
  intro h1 h2 n h4
  by_cases h : n = 4
  · exact h1 n h4 h
  · exact h2 n h4 h

end OMA.R_oeis_a113547_R1_H2_R1
