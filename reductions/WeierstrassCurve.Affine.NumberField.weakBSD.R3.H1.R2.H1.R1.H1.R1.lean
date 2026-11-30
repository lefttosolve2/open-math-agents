import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H1
-- Credit: @Ankur-Deka

/-!
Same seam as the sibling `NumberField` reductions: extending the meromorphic continuation
of `E.LSeries` past `Re s = 3/2` down to `Re s > 1/2` is exactly potential modularity /
automorphy lifting, which is the modularity theorem for `K = ℚ` and open in general.
H1 covers `K = ℚ`; H2 covers every other number field; neither covers the other.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R1

def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∃ G : ℂ → ℂ, MeromorphicOn G {z | 1 / 2 < z.re} ∧
      AnalyticOnNhd ℂ G {z | 3 / 2 < z.re} ∧
      ∀ z : ℂ, 3 / 2 < z.re → G z = E.LSeries z

def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    ∃ G : ℂ → ℂ, MeromorphicOn G {z | 1 / 2 < z.re} ∧
      AnalyticOnNhd ℂ G {z | 3 / 2 < z.re} ∧
      ∀ z : ℂ, 3 / 2 < z.re → G z = E.LSeries z

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases h : Module.finrank ℚ K = 1
  · exact h1 K E h
  · exact h2 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R1
