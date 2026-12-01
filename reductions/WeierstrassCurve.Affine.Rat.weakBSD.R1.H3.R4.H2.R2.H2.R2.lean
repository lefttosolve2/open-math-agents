import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H2.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H2
-- Credit: @LiJiaHua1024

/-!
Splits the integral two-torsion family `y^2 = x(x^2 + a x + b)` (`a, b : ℤ`, `b ≠ 0`, `a^2 ≠ 4*b`)
into two disjoint arithmetic regimes according to whether the quadratic discriminant `a^2 - 4*b` is
a square in `ℤ`:
- `H1`: full rational two-torsion (`∃ k : ℤ, a ^ 2 - 4 * b = k ^ 2`), where `x^2 + a x + b` splits
  over `ℚ` and `W(ℚ)[2]` has order `4`;
- `H2`: cyclic rational two-torsion (`¬ ∃ k : ℤ, a ^ 2 - 4 * b = k ^ 2`), where `x^2 + a x + b` is
  irreducible over `ℚ` and `W(ℚ)[2]` has order `2`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H2_R2

open Filter
open scoped Topology

/-- Integral equations `y^2 = x(x^2 + a x + b)` with full rational two-torsion
(`a^2 - 4*b` is a square in `ℤ`). -/
def H1 : Prop := ∀ a b : ℤ, b ≠ 0 → a ^ 2 ≠ 4 * b →
  (∃ k : ℤ, a ^ 2 - 4 * b = k ^ 2) →
  let W : WeierstrassCurve.Affine ℚ := (⟨0, (a : ℚ), 0, (b : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)
  let X := fun (W : WeierstrassCurve.Affine ℚ) (n : ℕ) ↦
    Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : W.Point →+ W.Point).range) *
      Nat.card {x : W.tateShafarevich // (2 ^ n : ℕ) • x = 0}
  ∃ (L : ℂ → ℂ) (d : ℕ) (u : ℕ → ℕ), HasseWeil.HasMeromorphicContinuation W L ∧
      meromorphicOrderAt L 1 = d ∧ Tendsto u atTop atTop ∧
      Tendsto (fun n : ℕ ↦ Real.log (X W (u n)) / u n) atTop (𝓝 ((d : ℝ) * Real.log 2))

/-- Integral equations `y^2 = x(x^2 + a x + b)` with cyclic rational two-torsion
(`a^2 - 4*b` is not a square in `ℤ`). -/
def H2 : Prop := ∀ a b : ℤ, b ≠ 0 → a ^ 2 ≠ 4 * b →
  (¬ ∃ k : ℤ, a ^ 2 - 4 * b = k ^ 2) →
  let W : WeierstrassCurve.Affine ℚ := (⟨0, (a : ℚ), 0, (b : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)
  let X := fun (W : WeierstrassCurve.Affine ℚ) (n : ℕ) ↦
    Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : W.Point →+ W.Point).range) *
      Nat.card {x : W.tateShafarevich // (2 ^ n : ℕ) • x = 0}
  ∃ (L : ℂ → ℂ) (d : ℕ) (u : ℕ → ℕ), HasseWeil.HasMeromorphicContinuation W L ∧
      meromorphicOrderAt L 1 = d ∧ Tendsto u atTop atTop ∧
      Tendsto (fun n : ℕ ↦ Real.log (X W (u n)) / u n) atTop (𝓝 ((d : ℝ) * Real.log 2))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2.H2 := by
  intro hfull hsingle a b hb hab
  classical
  by_cases hsq : ∃ k : ℤ, a ^ 2 - 4 * b = k ^ 2
  · exact hfull a b hb hab hsq
  · exact hsingle a b hb hab hsq

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H2_R2
