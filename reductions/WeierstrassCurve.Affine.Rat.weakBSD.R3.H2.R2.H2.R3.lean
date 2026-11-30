import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2
-- Credit: @LiJiaHua1024

/-!
# Splitting the congruent-number analytic rank-zero step via rational right triangles

Splits `WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2` into two classical,
independent ingredients:

* `H1`: Analytic rank zero (`meromorphicOrderAt L 1 = 0`) on the congruent-number
  CM curve `v • (y² = x³ - n² x)` (for squarefree `n` outside the excluded ordered
  family) rules out any rational right triangle of area `n` (Coates–Wiles / Tunnell).
* `H2`: Every primitive integer quartic solution `r * s * (r - s) * (r + s) = n * w²`
  with `0 < s < r`, `IsCoprime r s`, and `Odd (r - s)` constructs a rational right
  triangle of area `n` via `((r² - s²) / |w|, 2 * r * s / |w|, (r² + s²) / |w|)`.
-/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R3

/-- Analytic order zero at `s = 1` for the congruent-number curve `v • (y² = x³ - n² x)`
excludes any rational right triangle of area `n`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (v : VariableChange ℚ) (L : ℂ → ℂ), Squarefree n →
    (¬ ((∀ p ∈ n.«primeFactors», p % 8 = 3) ∧
      ∀ p ∈ n.«primeFactors», ∀ q ∈ n.«primeFactors», p < q → IsSquare (p : ZMod q))) →
    let E : WeierstrassCurve.Affine ℚ := v • (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ)
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ¬ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (n : ℚ)

/-- A primitive integer solution of `r * s * (r - s) * (r + s) = n * w²`
yields a rational right triangle of area `n`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (r s w : ℤ), 0 < s → s < r → IsCoprime r s → Odd (r - s) →
    r * s * (r - s) * (r + s) = (n : ℤ) * w ^ 2 →
    ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (n : ℚ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2.H2 := by
  intro hno htri n v L hn hout E hL hzero r s w hs hsr hc ho heq
  exact hno n v L hn hout hL hzero (htri n r s w hs hsr hc ho heq)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R3
