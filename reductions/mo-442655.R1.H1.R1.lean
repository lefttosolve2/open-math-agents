import OMAReductions.R_mo_442655_R1
import Mathlib

/-!
# Step `mo-442655.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction places a parity-dependent value in a radius set:

    ∀ n : ℕ, 0 < n → (if Even n then Real.sqrt 2 else 2) ∈ radii n

The hypothesis `0 < n` is a legible lower bound with no upper bound, so its least element is `1`. The split is by `n = 1` versus `n ≠ 1`.

**The boundary case resolves the `if`-expression.** `n = 1` is **odd**, so `Even n` is false and the `if` selects the `else` branch — the branch's content is
`2 ∈ radii 1`, with no square root at all. That is a case where the split does not merely isolate the first index but also **fixes which branch of an internal
conditional applies**, which is a kind of boundary resolution the lane has not had before.

| boundary resolves | rounds |
|---|---|
| which disjunct / conjunct holds | 775–784 (biconditional), 789 (conjunction) |
| which value a truncated term takes | 845 (floor), 872 (parity adjustment) |
| **which branch of an `if` inside the conclusion** | **875** |

**The parity test is inside the conclusion, not a hypothesis**, so it is *not* an available axis. That is the mirror of round 856: there `Odd n` was a hypothesis and
a parity split was available-but-worse; here `Even n` is a subterm of the conclusion and a parity split is not available at all — the `if` would have to be
rewritten before splitting on it, which is proof work, not a reduction.

**Both `Real.sqrt 2` and `2` must be reproduced**, with the `if`'s branch order `then`/`else` preserved — swapping them gives a different function of `n` and would
compile.

**Round 869's check passes**: the conclusion is a membership `… ∈ radii n`, not an equality to the bound value.

**Occupancy**: `mo-442655.R1.H1.R1` absent from the 28,644-path set (round 871's instrument). Submit will confirm.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_mo_442655_R1` with `open OMA.S_mo_442655`, repeated below (round 621 — `radii`
unqualified). Namespace convention verified by the check (round 856). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No `let`,
no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the `if`-expression.
-/

-- Reduction mo-442655.R1.H1.R1 of step mo-442655.R1.H1
-- Credit: @thread3d

namespace OMA.R_mo_442655_R1_H1_R1

open OMA.S_mo_442655

/-- The least admissible `n = 1`, where `Even n` is false and the `if` selects `2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n = 1 → (if Even n then Real.sqrt 2 else 2) ∈ radii n

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 1 → (if Even n then Real.sqrt 2 else 2) ∈ radii n

theorem main : H1 → H2 → OMA.R_mo_442655_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_mo_442655_R1_H1_R1
