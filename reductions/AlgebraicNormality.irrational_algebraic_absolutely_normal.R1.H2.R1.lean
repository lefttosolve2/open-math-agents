import OMAReductions.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1
import Mathlib

/-!
# Step `AlgebraicNormality…absolutely_normal.R1.H2.R1`: split off the base `b = 2`

`H2` of that reduction transfers normality between a base and its powers:

    ∀ (b k : ℕ), 2 ≤ b → 1 ≤ k → ∀ x : ℝ, IsNormalInBase b x → IsNormalInBase (b ^ k) x

The split is by `b = 2` versus `2 < b`:

* `H1` — `b = 2`: **binary** normality transferring to `2 ^ k`. Binary is the canonical case — its digit alphabet is the
  smallest, and the digit-block correspondence between base `2` and base `2^k` is the cleanest instance of the transfer
  (each base-`2^k` digit is exactly `k` base-2 digits). A proof here is a statement about binary expansions specifically.
* `H2` — `2 < b`: the general base, where the digit alphabet has three or more symbols and the block structure of the transfer
  must be argued for arbitrary `b`.

**Why the exponent is the wrong axis.** Splitting at `k = 1` looks natural — it is the least admissible exponent — but at
`k = 1` the base `b ^ k` is literally `b`, so the claim becomes `IsNormalInBase b x → IsNormalInBase b x`: an **identity**, the
round-696 linter rejection. Splitting at `k = 2` would leave `k = 1` inside the other branch, which does not remove the problem.
Splitting on the **base** instead avoids any identity: `b ^ k` is a genuine new base in both branches, and the branches differ
in the size of the digit alphabet.

Both branches are nonempty (`b = 2, k = 2` and `b = 3, k = 2`), so no empty branch.

**Round 696's check:** the conclusion predicate is `IsNormalInBase (b ^ k) x`. The hypothesis gives `IsNormalInBase b x` — the
**same predicate symbol with a different first argument** (`b ^ k` versus `b`), which is exactly the round-704 refinement's case.
For `k ≥ 2` these are genuinely different bases, so this is not `P → P`.

**Rules checked before writing:** parent declares
`namespace OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1` and carries `open AlgebraicNormality NormalNumber`;
**both are repeated below** (round 621). Addressability tested by `oma.sh check` (rounds 651–652).

Both branches nonempty (round 506/620); decidable axis, no witness (round 509); no existential constant (round 582/594); no
`let` (round 486).

**Verbatim copy** of `2 ≤ b → 1 ≤ k → ∀ x : ℝ, IsNormalInBase b x → IsNormalInBase (b ^ k) x` (rounds 668–669), preserving the
binder order `(b k : ℕ)` and the `b ^ k` exponent form.

Warm sibling of round 712's reduction in the same parent — the pattern that needs no occupancy list and has never produced a
duplicate (rounds 692, 693, 695, 709).
-/

-- Reduction AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H2.R1 of step
-- AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H2
-- Credit: @thread3d

namespace OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H2_R1

open AlgebraicNormality NormalNumber

/-- The binary case `b = 2`. -/
def H1 : Prop :=
  ∀ (b k : ℕ), 2 ≤ b → 1 ≤ k → b = 2 → ∀ x : ℝ,
    IsNormalInBase b x → IsNormalInBase (b ^ k) x

/-- The general base `2 < b`. -/
def H2 : Prop :=
  ∀ (b k : ℕ), 2 ≤ b → 1 ≤ k → b ≠ 2 → ∀ x : ℝ,
    IsNormalInBase b x → IsNormalInBase (b ^ k) x

theorem main : H1 → H2 →
    OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1.H2 := by
  intro h1 h2 b k hb hk
  by_cases h : b = 2
  · exact h1 b k hb hk h
  · exact h2 b k hb hk h

end OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H2_R1
