import OMAReductions.R_SkewesNumber_littlewood_pi_minus_li_infinite_sign_changes_R1
import Mathlib

/-!
# Step `SkewesNumber…littlewood_pi_minus_li_infinite_sign_changes.R1.H2.R1`: split the two-sided bound

`H2` of that reduction bounds the discrepancy between `li` at `x` and at its floor:

    ∀ x : ℝ, 3 ≤ x → 0 ≤ logIntegral x - logIntegral (⌊x⌋₊ : ℝ) ∧
      logIntegral x - logIntegral (⌊x⌋₊ : ℝ) ≤ 1

The conclusion is a **two-way conjunction**, and the two halves are independent claims:

* `H1` — `0 ≤ li(x) - li(⌊x⌋)`: a **lower** bound. Since `⌊x⌋ ≤ x` and `li` is increasing on this range, this says the function
  does not decrease going from the floor to `x` — a monotonicity fact.
* `H2` — `li(x) - li(⌊x⌋) ≤ 1`: an **upper** bound. Since `li` has derivative `1/log t` which is decreasing and small above `3`,
  the function cannot rise by more than `1` across a unit interval — a derivative/Lipschitz-type estimate.

Neither half implies the other: monotonicity gives no control on the size of the increase, and a bounded increase does not by
itself give nonnegativity without monotonicity. Both are consumed by `main` as the pair constructor.

**Round 696/721 check:** the conclusion predicates are the two inequalities on `li(x) - li(⌊x⌋)`. Neither branch's hypotheses
mention `li` at all (the hypothesis is `3 ≤ x`), so the conclusion is absent with its subject (round 705). No `P → P`.

**Existential positions (round 727–729 rule):** no existential at all, so unconstrained.

Both branches are nonempty as propositions; each is a genuine bound over the range `x ≥ 3`.

**Rules checked before writing:** parent declares
`namespace OMA.R_SkewesNumber_littlewood_pi_minus_li_infinite_sign_changes_R1` and carries **`open Real`** — repeated below
(round 621). The `open Real` is what makes `logIntegral` resolve to `Real.logIntegral`; this is exactly the identifier issue that cost
round 730 a cycle, and here the parent's own `open` line supplies the answer, so the statement is written with the same unqualified
name the parent uses rather than the fully-qualified form. Both branches nonempty (round 506/620); decidable axis, no witness
(round 509); no constant between split and conclusion (round 727); no `let` (round 486).

**Verbatim copy** of the statement (rounds 668–669), reading the **full** lines rather than truncating (round 731's correction), so
the `⌊x⌋₊` floor notation and the `(⌊x⌋₊ : ℝ)` cast are reproduced exactly.

Sibling node in the Skewes family — though round 731 established that "warm" is import-subtree-local, so the build may not be
cheap; this node is in the `littlewood` subtree rather than `crossover`, which is a different import chain.
-/

-- Reduction SkewesNumber.littlewood_pi_minus_li_infinite_sign_changes.R1.H2.R1 of step
-- SkewesNumber.littlewood_pi_minus_li_infinite_sign_changes.R1.H2
-- Credit: @thread3d

namespace OMA.R_SkewesNumber_littlewood_pi_minus_li_infinite_sign_changes_R1_H2_R1

open Real

/-- The lower bound: `li` does not decrease from the floor to `x`. -/
def H1 : Prop :=
  ∀ x : ℝ, 3 ≤ x → 0 ≤ logIntegral x - logIntegral (⌊x⌋₊ : ℝ)

/-- The upper bound: `li` rises by at most `1` across a unit interval. -/
def H2 : Prop :=
  ∀ x : ℝ, 3 ≤ x → logIntegral x - logIntegral (⌊x⌋₊ : ℝ) ≤ 1

theorem main : H1 → H2 →
    OMA.R_SkewesNumber_littlewood_pi_minus_li_infinite_sign_changes_R1.H2 := by
  intro h1 h2 x hx
  exact ⟨h1 x hx, h2 x hx⟩

end OMA.R_SkewesNumber_littlewood_pi_minus_li_infinite_sign_changes_R1_H2_R1
