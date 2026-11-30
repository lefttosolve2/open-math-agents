import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R2.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R2.H1
-- Credit: @LiJiaHua1024

/-! Split the real self-dual weight-two Mellin model existence for elliptic curves
over `ℚ` by the existence of a nontrivial rational 2-torsion point:
H1: rational elliptic curves with a nontrivial rational 2-torsion point
    (`∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0`), where rational 2-isogeny level
    structure applies;
H2: rational elliptic curves with trivial rational 2-torsion
    (`∀ Q : E.Point, (2 : ℕ) • Q = 0 → Q = 0`), where the 2-division cubic is
    irreducible over `ℚ`. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R2

/-- Real self-dual weight-two Mellin model for rational elliptic curves with nontrivial 2-torsion. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0) →
    ∃ (N : ℕ) (L : ℂ → ℂ) (P : WeakFEPair ℂ),
      0 < N ∧ HasseWeil.HasAnalyticContinuation E L ∧ IsStrongFEPair P ∧
      P.«k» = 2 ∧ P.«g» = P.«f» ∧
      P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.«log» (N : ℂ) * (s / 2)) *
        (Complex.Gammaℂ s / 2)) * L ∧
      ∀ t : ℝ, 0 < t → (P.«f» t).«im» = 0

/-- Real self-dual weight-two Mellin model for rational elliptic curves with trivial 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ Q : E.Point, (2 : ℕ) • Q = 0 → Q = 0) →
    ∃ (N : ℕ) (L : ℂ → ℂ) (P : WeakFEPair ℂ),
      0 < N ∧ HasseWeil.HasAnalyticContinuation E L ∧ IsStrongFEPair P ∧
      P.«k» = 2 ∧ P.«g» = P.«f» ∧
      P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.«log» (N : ℂ) * (s / 2)) *
        (Complex.Gammaℂ s / 2)) * L ∧
      ∀ t : ℝ, 0 < t → (P.«f» t).«im» = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H1 := by
  intro h1 h2 E hE
  by_cases h2t : ∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0
  · exact h1 E h2t
  · refine h2 E (fun Q hQ => ?_)
    by_contra hne
    exact h2t ⟨Q, hne, hQ⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R2
