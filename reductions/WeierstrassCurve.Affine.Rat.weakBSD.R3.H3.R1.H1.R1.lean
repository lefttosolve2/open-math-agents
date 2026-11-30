import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H1
-- Credit: @LiJiaHua1024

/-! Split the Hasse-Weil analytic continuation (modularity over `ℚ`) by the
existence of a nontrivial rational 2-torsion point:
H1: rational elliptic curves with a nontrivial rational 2-torsion point
    (`∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0`), where the mod-2 Galois
    representation is reducible;
H2: rational elliptic curves with trivial rational 2-torsion
    (`∀ Q : E.Point, (2 : ℕ) • Q = 0 → Q = 0`), where the 2-division cubic
    is irreducible over `ℚ`. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H1_R1

/-- Hasse-Weil analytic continuation for rational elliptic curves with nontrivial 2-torsion. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0) →
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

/-- Hasse-Weil analytic continuation for rational elliptic curves with trivial 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ Q : E.Point, (2 : ℕ) • Q = 0 → Q = 0) →
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1.H1 := by
  intro h1 h2 E hE
  by_cases h2t : ∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0
  · exact h1 E h2t
  · refine h2 E (fun Q hQ => ?_)
    by_contra hne
    exact h2t ⟨Q, hne, hQ⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H1_R1
