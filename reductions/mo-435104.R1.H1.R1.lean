import OMAReductions.R_mo_435104_R1
import Mathlib

/-!
# Step `mo-435104.R1.H1.R1`: split off the least admissible `k = 1`

`H1` of that reduction is a defining recurrence for an entry function:

    ∀ (n k : ℕ), 0 < k → entries n k = ((k * H n k + H n (k-1) : ℕ) : ℚ)

The hypothesis `0 < k` is a legible lower bound on `k`, whose least element is `1`. The split is by `k = 1` versus `k ≠ 1`.

**The boundary is where the lagged term `k - 1` reaches zero.** At `k = 1` the recurrence reads `entries n 1 = ((1 * H n 1 + H n 0 : ℕ) : ℚ)` — the term `H n 0`
is the base of the recurrence and `k - 1` is exactly at its floor. So this is the round-845/847 configuration: a legible bound tuned so that the boundary is the
first non-saturated index.

| round | lag | hypothesis | boundary vs floor |
|---|---|---|---|
| 845 | `n - 1` | `0 < n` | **is** the floor |
| 847 | `n - 5`, `n - 10` | `11 < n` | first non-saturated, twice |
| **877** | **`k - 1`** | **`0 < k`** | **is the floor** |

**The double cast `((… : ℕ) : ℚ)` must be reproduced exactly.** The sum `k * H n k + H n (k-1)` is computed in `ℕ` and *then* coerced to `ℚ` — not computed in `ℚ`.
Writing `((k * H n k : ℚ) + (H n (k-1) : ℚ))` would be a different expression, and for a recurrence whose terms can exceed `ℕ` in a hypothetical negative case the two
would differ. The parenthesisation `((… : ℕ) : ℚ)` is load-bearing, and this is the first **nested** cast the lane has copied — an earlier one was a single cast
(rounds 847–849), a later one a cast whose absence changed the exponent (round 850).

**`k*H n k` is written without spaces** in the parent — `k*H n k`, not `k * H n k`. Cosmetic in Lean, reproduced as given.

**Occupancy verified per path**: `mo-435104.R1.H1.R1` absent from the refreshed 28,705-path set. Round 876's lesson applied literally: check the *candidate path*, not
the parent.

Both branches are nonempty (`k = 1` and `k = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_mo_435104_R1` with `open OMA.S_mo_435104`, repeated below (round 621). Namespace convention
verified by the check (round 856). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`;
verbatim copy.
-/

-- Reduction mo-435104.R1.H1.R1 of step mo-435104.R1.H1
-- Credit: @thread3d

namespace OMA.R_mo_435104_R1_H1_R1

open OMA.S_mo_435104

/-- The least admissible `k = 1`, where `k - 1` reaches zero. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 0 < k → k = 1 → entries n k = ((k*H n k + H n (k-1) : ℕ) : ℚ)

/-- The remaining range `k ≠ 1`. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 0 < k → k ≠ 1 → entries n k = ((k*H n k + H n (k-1) : ℕ) : ℚ)

theorem main : H1 → H2 → OMA.R_mo_435104_R1.H1 := by
  intro h1 h2 n k hk
  by_cases h : k = 1
  · exact h1 n k hk h
  · exact h2 n k hk h

end OMA.R_mo_435104_R1_H1_R1
