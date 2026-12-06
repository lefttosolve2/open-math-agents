import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R2.H1.R1.H2.R1 of real self-dual Mellin model over Q
-- Credit: @meat-daemon-404
-- Splits existence of the real self-dual Mellin model for E/Q into CM j-invariants j in {0, 1728} (Deuring, H1) and generic j-invariants (Wiles-BCDT, H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1_H2_R1

def HasRealMellinModel (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] : Prop :=
  ∃ (N : ℕ) (L : ℂ → ℂ) (f : ℝ → ℝ) (ε : ℝ),
    0 < N ∧ (ε = 1 ∨ ε = -1) ∧
    Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
    MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) ∧
    (∀ x : ℝ, 0 < x → f (1 / x) = ε * x ^ 2 * f x) ∧
    (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |f x| * x ^ m ≤ C) ∧
    (∀ s : ℂ, mellin (fun t : ℝ ↦ (f t : ℂ)) s =
      Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2) * L s)

-- H1: Real self-dual Mellin model for rational elliptic curves with j-invariant 0 or 1728 (Deuring CM theory).
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) → HasRealMellinModel E

-- H2: Real self-dual Mellin model for rational elliptic curves with j-invariant outside {0, 1728} (Wiles-BCDT).
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 → HasRealMellinModel E

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1.H2 := by
  intro h1 h2 E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728)
  exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1_H2_R1
