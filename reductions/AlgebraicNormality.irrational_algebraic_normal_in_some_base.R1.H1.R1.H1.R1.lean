import OMAReductions.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1
import Mathlib

/-!
# Step `AlgebraicNormality…H1.R1.H1.R1`: split off the base `b = 2`

`H1` of that reduction asserts that **normality in a base is preserved by adding a rational**:

    ∀ b, 2 ≤ b → ∀ x : ℝ, ∀ s : ℚ, IsNormalInBase b x → IsNormalInBase b (x + s)

The hypothesis `2 ≤ b` makes `b = 2` the smallest admissible base, so the split is by `b = 2` versus `2 < b`:

* `H1` — `b = 2`: **binary normality**. This is the base in which normality is most often stated and the one for which
  the digit-expansion structure is simplest (digits `0,1`); it is also the base featured in the normality literature's
  standard examples. A proof for `b = 2` is a statement about binary expansions specifically.
* `H2` — `2 < b`: the general base. Here the digit alphabet has at least three symbols and the argument must handle
  arbitrary `b`, including the carry structure of adding a rational `s` in base `b` — which differs from binary in that
  carries can propagate through more than one position in more ways.

Both branches are nonempty (`b = 2` and `b = 3` both satisfy `2 ≤ b`), so there is no empty branch. The conclusion is a
single predicate, so the glue is a plain `by_cases`, and the witness form (`x`, `s`) is unchanged between branches.

**Rules checked before writing:** parent declares
`namespace OMA.R_AlgebraicNormality_…_R1_H1_R1` (round 619); its `open NormalNumber` is repeated below (round 621);
both branches inhabited (round 506/620).

This family was chosen for having **three** splittable hypotheses, per the runway policy validated across rounds
631–633 and 634–636.
-/

-- Reduction AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1.R1.H1.R1 of step
-- AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1.R1.H1
-- Credit: @thread3d

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1_H1_R1

open NormalNumber

/-- The binary case `b = 2`. -/
def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b → b = 2 → ∀ (x : ℝ) (s : ℚ), IsNormalInBase b x → IsNormalInBase b (x + (s : ℝ))

/-- The general base `2 < b`. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → b ≠ 2 → ∀ (x : ℝ) (s : ℚ), IsNormalInBase b x → IsNormalInBase b (x + (s : ℝ))

theorem main : H1 → H2 →
    OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1.H1 := by
  intro h1 h2 b hb
  by_cases h : b = 2
  · exact h1 b hb h
  · exact h2 b hb h

end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1_H1_R1
