import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R2.H1.R2 of modularity / strong functional equation pair over Q
-- Credit: @meat-daemon-404
-- Splits modularity over Q into the special CM j-invariants j in {0, 1728} (Deuring, H1) and generic j-invariants (Wiles-BCDT, H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R2

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

def HasModularFEPair (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] : Prop :=
  ∃ (N : ℕ) (L : ℂ → ℂ) (P : WeakFEPair ℂ),
    0 < N ∧ HasseWeil.HasAnalyticContinuation E L ∧ IsStrongFEPair P ∧
    P.k = 2 ∧ P.g = P.f ∧
    P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
      (Complex.Gammaℂ s / 2)) * L ∧
    ∀ t : ℝ, 0 < t → (P.f t).im = 0

-- H1: Strong functional equation pair for rational elliptic curves with j-invariant 0 or 1728 (Deuring CM theory).
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) → HasModularFEPair E

-- H2: Strong functional equation pair for rational elliptic curves with j-invariant outside {0, 1728} (Wiles-BCDT).
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 → HasModularFEPair E

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H1 := by
  intro h1 h2 E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728)
  exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R2
