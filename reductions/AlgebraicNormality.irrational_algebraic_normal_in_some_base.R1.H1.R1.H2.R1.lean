import OMAReductions.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1
import Mathlib

/-!
# Step `AlgebraicNormality…H1.R1.H2.R1`: split on the sign of the multiplier

`H2` of that reduction asserts that normality in a base is preserved by multiplying by a **nonzero integer**:

    ∀ b, 2 ≤ b → ∀ x : ℝ, ∀ m : ℤ, m ≠ 0 → IsNormalInBase b x → IsNormalInBase b (m · x)

The split is by the **sign of `m`**:

* `H1` — `0 < m`: a positive multiplier. Here `m · x` is obtained by scaling `x` upward; the digit expansion of
  `m · x` in base `b` relates to that of `x` through multiplication by a fixed natural number, and no sign handling is
  involved.
* `H2` — `m < 0`: a negative multiplier. Now `m · x = -(|m| · x)`, so the argument must additionally establish that
  **negation preserves normality** in base `b` — a fact about how the digit string of `-y` relates to that of `y`
  (they agree from the first position where the two expansions differ, which is a genuine digit-level statement, not a
  formal one). This branch is not reducible to the positive case without that extra step.

Together with `m ≠ 0`, the two branches are exhaustive (`0 < m ∨ m < 0`), and both are inhabited (`m = 1` and `m = -1`
both satisfy the hypotheses). So there is no empty branch, and the two branches require genuinely different
arguments.

**Rules checked before writing:** parent declares
`namespace OMA.R_AlgebraicNormality_…_R1_H1_R1` (round 619); its `open NormalNumber` is repeated below (round 621); both
branches inhabited (round 506/620).

Second of the family's three splittable hypotheses, per the runway policy — the run continues to be cheap because the
parent module is already compiled.
-/

-- Reduction AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1.R1.H2.R1 of step
-- AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1_H2_R1

open NormalNumber

/-- The positive multiplier case. -/
def H1 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (x : ℝ) (m : ℤ), m ≠ 0 → IsNormalInBase b x → 0 < m →
    IsNormalInBase b ((m : ℝ) * x)

/-- The negative multiplier case, which additionally needs that negation preserves normality. -/
def H2 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (x : ℝ) (m : ℤ), m ≠ 0 → IsNormalInBase b x → m < 0 →
    IsNormalInBase b ((m : ℝ) * x)

theorem main : H1 → H2 →
    OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1.H2 := by
  intro h1 h2 b hb x m hm0 hx
  rcases lt_trichotomy m 0 with hneg | hzero | hpos
  · exact h2 b hb x m hm0 hx hneg
  · exact absurd hzero hm0
  · exact h1 b hb x m hm0 hx hpos

end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1_H2_R1
