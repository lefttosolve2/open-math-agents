import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R4 of local reflection functional equation at s = 1
-- Credit: @meat-daemon-404
-- Splits the local reflection functional equation F(s) = eps * exp(a*(1-s)) * F(2-s) by field degree: 1 (H1), 2 (H2), >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R4

open Filter
open scoped Topology

def HasLocalReflection (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) : Prop :=
  ∃ (a : ℝ) (ε : ℂ), ∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re →
      F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    ∃ᶠ s in 𝓝[≠] (1 : ℂ), F s = ε * Complex.exp ((a : ℂ) * (1 - s)) * F (2 - s)

-- H1: Local reflection functional equation over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → HasLocalReflection K E

-- H2: Local reflection functional equation over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → HasLocalReflection K E

-- H3: Local reflection functional equation over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K → HasLocalReflection K E

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R4
