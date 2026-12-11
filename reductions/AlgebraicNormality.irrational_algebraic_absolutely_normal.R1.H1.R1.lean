import OMAReductions.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1
import Mathlib

/-!
# Step `AlgebraicNormality…absolutely_normal.R1.H1.R1`: split on the sign of the multiplier

`H1` of that reduction says normality in a base is preserved by multiplying by a **nonzero rational**:

    ∀ b, 2 ≤ b → ∀ (x : ℝ) (r : ℚ), r ≠ 0 → IsNormalInBase b x → IsNormalInBase b ((r : ℝ) * x)

The split is by the **sign of `r`**:

* `H1` — `0 < r`: a positive rational multiplier. Writing `r = p/q` with `p, q > 0`, the scaling is `x ↦ (p/q) x`, whose
  digit expansion relates to that of `x` through multiplication by the fixed integer `p` followed by division by `q` — no sign
  handling is needed at any stage.
* `H2` — `r < 0`: now `(r : ℝ) * x = -((|r| : ℝ) * x)`, so the argument must additionally establish that **negation preserves
  normality** in base `b` — the digit-level fact that the expansions of `y` and `-y` agree from the first position where they
  differ. That is a genuine extra step, not a notational variant of the positive case.

**Why not `r = 1`.** That would isolate the multiplier `1`, where `(1 : ℝ) * x = x` — an **identity**, so the branch would be
`IsNormalInBase b x → IsNormalInBase b x`, the round-696 linter rejection. The sign split avoids it: neither branch is a
tautology, and the branches differ in whether a reflection argument is required.

Both branches are nonempty (`r = 1/2` and `r = -1/2` both satisfy `r ≠ 0`), so no empty branch.

**Round 696's check:** the conclusion predicate is `IsNormalInBase b ((r : ℝ) * x)`. Neither branch has it among the hypotheses
(which are `2 ≤ b`, `r ≠ 0`, the sign condition, and `IsNormalInBase b x`). Note the hypothesis and conclusion involve
**different arguments** (the same predicate symbol), the round-704 refinement — so this is not a disguised `P → P`.

**Rules checked before writing:** parent declares
`namespace OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1` and carries **two** `open` lines —
`open AlgebraicNormality NormalNumber`; **both are repeated below** (round 621). Its `main` concludes a named reduction
namespace, and addressability is tested by `oma.sh check` per rounds 651–652 rather than predicted.

Both branches nonempty (round 506/620); decidable axis, no witness (round 509); no existential constant (round 582/594); no
`let` (round 486).

**Verbatim copy** of `2 ≤ b → ∀ (x : ℝ) (r : ℚ), r ≠ 0 → IsNormalInBase b x → IsNormalInBase b ((r : ℝ) * x`
(rounds 668–669), preserving the `(r : ℝ)` cast and the order of the binders.

This is a sibling of the `normal_in_some_base` family reduced at rounds 637–639 — same `IsNormalInBase` framework, different
operation — but it is a **distinct family**, not a sibling hypothesis of one of those parents, so it required a cold open.
-/

-- Reduction AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H1.R1 of step
-- AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H1
-- Credit: @thread3d

namespace OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H1_R1

open AlgebraicNormality NormalNumber

/-- The positive multiplier case. -/
def H1 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (x : ℝ) (r : ℚ), r ≠ 0 → 0 < r → IsNormalInBase b x → IsNormalInBase b ((r : ℝ) * x)

/-- The negative multiplier case, which additionally needs that negation preserves normality. -/
def H2 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (x : ℝ) (r : ℚ), r ≠ 0 → r < 0 → IsNormalInBase b x → IsNormalInBase b ((r : ℝ) * x)

theorem main : H1 → H2 →
    OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1.H1 := by
  intro h1 h2 b hb x r hr0 hx
  rcases lt_trichotomy r 0 with hneg | hzero | hpos
  · exact h2 b hb x r hr0 hneg hx
  · exact absurd hzero hr0
  · exact h1 b hb x r hr0 hpos hx

end OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H1_R1
