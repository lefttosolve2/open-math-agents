import OMAReductions.R_oeis_a081352_R1
import Mathlib

/-!
# Step `oeis-a081352.R1.H2.R1`: split off the least admissible `n = 4`

`H2` of that reduction asserts that `threshold n` is the least positive `D` preserving `n`:

    ∀ n : ℕ, 4 ≤ n → IsLeast {D : ℕ | 0 < D ∧ preserves n D} (threshold n)

The hypothesis `4 ≤ n` is a legible **non-strict** lower bound, so its least element is **`4`**. The split is by `n = 4` versus `n ≠ 4`.

**The same parent's `H3` was reduced at round 964**, which gives this reduction a per-parent addressability guarantee (round 794's rule). That is the constructive use of the
rule: rather than testing a fresh family, take the second hypothesis of one already known to be addressable.

**Why `4` and not `3`** — the same reason as round 964: the statement references `threshold n`, whose defining formula contains `n - 3` three times, and `4` is the least `n`
keeping all three off the truncated floor. The bound is fixed by the *other* hypothesis's expression, even though this statement never writes it out.

> A bound can be inherited from a sibling statement. `4 ≤ n` looks arbitrary here; it is not, and the reason lives in `H3`.

**Round 959's shortcut applies: the conclusion's value is a function of `n`.** The claimed least element is `threshold n`, which varies with `n`, so it cannot collide with the
boundary value `4`. No false-branch evaluation needed.

**The set-builder binds `D`**, and `preserves n D` is a two-argument predicate with `n` free inside it. So `D` supplies no axis (rounds 839–843), and `n` is the only free variable.

**`0 < D`** is a positivity filter on the *member* variable, not on `n` — so it does not affect the boundary (round 937's witness-versus-split-variable distinction).

**`IsLeast` in conclusion position** — named predicate, no structural split (round 889).

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a081352_R1` with one `open`; repeated (round 621). Namespace convention verified by the check
(round 856). **Occupancy verified per path**; absent from the refreshed 29,256-path set. No casts in this statement (unlike the sibling `H3`), so transcription risk is low.
-/

-- Reduction oeis-a081352.R1.H2.R1 of step oeis-a081352.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a081352_R1_H2_R1

open OMA.S_oeis_a081352

/-- The least admissible `n = 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n = 4 → IsLeast {D : ℕ | 0 < D ∧ preserves n D} (threshold n)

/-- The remaining range `n ≠ 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≠ 4 → IsLeast {D : ℕ | 0 < D ∧ preserves n D} (threshold n)

theorem main : H1 → H2 → OMA.R_oeis_a081352_R1.H2 := by
  intro h1 h2 n h4
  by_cases h : n = 4
  · exact h1 n h4 h
  · exact h2 n h4 h

end OMA.R_oeis_a081352_R1_H2_R1
