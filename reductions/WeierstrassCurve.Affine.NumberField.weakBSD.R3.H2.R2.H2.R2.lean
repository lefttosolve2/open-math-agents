import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R2.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R2.H2
-- Credit: @LiJiaHua1024

/-! Split the coarse one-sided dyadic scale comparison for 2-power descent
quotients `D(n) = |E(K) / 2^n E(K)|` over a number field `K` by the existence
of a nontrivial `K`-rational 2-torsion point on `E`:
H1: elliptic curves with a nontrivial `K`-rational 2-torsion point
    (`∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0`), where rational 2-isogeny
    descent factors the dyadic descent quotients;
H2: elliptic curves with trivial `K`-rational 2-torsion
    (`∀ Q : E.Point, (2 : ℕ) • Q = 0 → Q = 0`), where the 2-division cubic is
    irreducible over `K` and full 2-descent proceeds via cubic etale algebras. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R2

open Filter

/-- Coarse one-sided dyadic scale comparison for curves with nontrivial `K`-rational 2-torsion. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    (∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0) →
    HasseWeil.HasMeromorphicContinuation E L →
    let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range)
    let z (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
    ∃ᶠ n in atTop, (D (n+1) : ℝ) * ‖L (z (n+1))‖ ≤ (3/2 : ℝ) * (D n : ℝ) * ‖L (z n)‖

/-- Coarse one-sided dyadic scale comparison for curves with trivial `K`-rational 2-torsion. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    (∀ Q : E.Point, (2 : ℕ) • Q = 0 → Q = 0) →
    HasseWeil.HasMeromorphicContinuation E L →
    let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range)
    let z (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
    ∃ᶠ n in atTop, (D (n+1) : ℝ) * ‖L (z (n+1))‖ ≤ (3/2 : ℝ) * (D n : ℝ) * ‖L (z n)‖

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  by_cases h2t : ∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0
  · exact h1 K E L h2t hL
  · refine h2 K E L (fun Q hQ => ?_) hL
    by_contra hne
    exact h2t ⟨Q, hne, hQ⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R2
