import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H4.R1.H2.R2 of weighted exponential series boundedness near 0+
-- Credit: @meat-daemon-404
-- Splits boundedness near 0+ of the weighted exponential series for non-totally-real non-CM fields into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H2_R2

open Filter Topology NumberField Asymptotics

def HasBoundedWeightedExp (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
    (fun t : ℝ ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * (E.LFunction (n + 1) : ℂ) *
      Real.exp (-((n + 1 : ℕ) : ℝ) * t)) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ)

-- H1: Boundedness near 0+ for curves with j-invariant 0 or 1728 over non-totally-real non-CM fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K → (E.j = 0 ∨ E.j = 1728) →
    HasBoundedWeightedExp K E

-- H2: Boundedness near 0+ for generic curves over non-totally-real non-CM fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K → E.j ≠ 0 → E.j ≠ 1728 →
    HasBoundedWeightedExp K E

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1.H2 := by
  intro h1 h2 K _ _ _ E _ htr hcm
  by_cases hj0 : E.j = 0
  · exact h1 K E htr hcm (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 K E htr hcm (Or.inr hj1728)
  exact h2 K E htr hcm hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H2_R2
