import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H1
-- Credit: @LiJiaHua1024

/-! Split the Gross-Zagier existence of an infinite-order rational point at
analytic rank one by the rational 2-torsion structure of the elliptic curve
over `ℚ`:
H1: rational elliptic curves with a nontrivial rational 2-torsion point
    (`∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0`), where rational 2-isogeny
    level structure and explicit 2-covering Heegner point descents apply;
H2: rational elliptic curves with trivial rational 2-torsion
    (`∀ Q : E.Point, (2 : ℕ) • Q = 0 → Q = 0`), where the 2-division cubic is
    irreducible over `ℚ` and full Gross-Zagier height comparison applies. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R2

/-- Infinite-order rational point at analytic rank one for curves with nontrivial rational 2-torsion. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

/-- Infinite-order rational point at analytic rank one for curves with trivial rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (∀ Q : E.Point, (2 : ℕ) • Q = 0 → Q = 0) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2.H1 := by
  intro h1 h2 E hE L hL hord
  by_cases h2t : ∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0
  · exact h1 E L h2t hL hord
  · refine h2 E L (fun Q hQ => ?_) hL hord
    by_contra hne
    exact h2t ⟨Q, hne, hQ⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R2
