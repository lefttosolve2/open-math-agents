import OMAReductions.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1
import Mathlib

/-!
# Step `AlgebraicNormality…H1.R1.H3.R1`: split on whether the divisor is a power of the base

`H3` of that reduction asserts that normality in base `b` is preserved by dividing by a nonzero natural:

    ∀ b, 2 ≤ b → ∀ x : ℝ, ∀ m : ℕ, m ≠ 0 → IsNormalInBase b x → IsNormalInBase b ((m:ℝ)⁻¹ * x)

The split is by whether **`m` is a power of the base**, i.e. `∃ k, m = b^k`:

* `H1` — `m = b^k` for some `k`. Then dividing by `m` is a **pure digit shift**: the base-`b` expansion of `m⁻¹ · x` is
  the expansion of `x` with its digit string shifted by `k` places (up to a leading-zero convention). Digit frequencies
  are invariant under such a shift, so normality passes across immediately — no distributional argument is needed.
* `H2` — `m` is **not** a power of `b`. Then the division genuinely mixes digits: `m⁻¹` has a non-terminating base-`b`
  expansion, and transferring normality requires an argument about how digit frequencies behave under multiplication by a
  fixed non-dyadic rational. This is the substantive branch.

The dichotomy is the right one because it separates "the operation is a relabelling of the digit string" from "the
operation changes the digit string" — a distinction that survives at any base, unlike a boundary on `m` itself (where
`m = 1` would give `1⁻¹ · x = x`, an identity, and so an uninformative branch — the guard established at round 638).

Both branches are inhabited: `m = b` is a power of `b`, and `m = 2b` is not (for `b ≥ 2`, `2b` is a power of `b` only in
degenerate coincidences). So there is no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_AlgebraicNormality_…_R1_H1_R1` (round 619); its
`open NormalNumber` is repeated below (round 621); both branches inhabited (round 506/620); neither branch is an
identity (round 638).

Third and final hypothesis of the family opened at round 637.
-/

-- Reduction AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1.R1.H3.R1 of step
-- AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1.R1.H3
-- Credit: @thread3d

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1_H3_R1

open NormalNumber

/-- The case where the divisor is a power of the base: a pure digit shift. -/
def H1 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (x : ℝ) (m : ℕ), m ≠ 0 → IsNormalInBase b x → (∃ k : ℕ, m = b ^ k) →
    IsNormalInBase b ((m : ℝ)⁻¹ * x)

/-- The case where the divisor is not a power of the base: digits genuinely mix. -/
def H2 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (x : ℝ) (m : ℕ), m ≠ 0 → IsNormalInBase b x → ¬ (∃ k : ℕ, m = b ^ k) →
    IsNormalInBase b ((m : ℝ)⁻¹ * x)

theorem main : H1 → H2 →
    OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1.H3 := by
  intro h1 h2 b hb x m hm0 hx
  by_cases h : ∃ k : ℕ, m = b ^ k
  · exact h1 b hb x m hm0 hx h
  · exact h2 b hb x m hm0 hx h

end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1_H3_R1
