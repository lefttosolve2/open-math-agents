import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2

/-!
# Riemann removable-singularity reduction for holomorphy on the critical strip

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2` (nonnegativity of
`meromorphicOrderAt G z` across the critical strip `1/2 < Re z ≤ 3/2`) to local punctured-disk
boundedness of `G`, factoring out Riemann's removable singularity criterion for meromorphic
functions.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R1

open Filter
open scoped Topology

/-- Riemann's removable singularity criterion: a meromorphic function `G : ℂ → ℂ` that is locally
bounded in a punctured neighborhood of `z` cannot have a pole at `z`. -/
def H1 : Prop :=
  ∀ (G : ℂ → ℂ) (z : ℂ),
    MeromorphicAt G z →
    (∃ C : ℝ, ∀ᶠ w in 𝓝[≠] z, ‖G w‖ ≤ C) →
    0 ≤ meromorphicOrderAt G z

/-- Local boundedness of the meromorphic continuation `G` of `L(E, s)` on punctured neighborhoods
across the critical strip `1/2 < Re z ≤ 3/2`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (G : ℂ → ℂ),
    MeromorphicOn G {z | 1 / 2 < z.re} →
    (∀ z : ℂ, 3 / 2 < z.re → G z = E.LSeries z) →
    ∀ z : ℂ, 1 / 2 < z.re → z.re ≤ 3 / 2 → ∃ C : ℝ, ∀ᶠ w in 𝓝[≠] z, ‖G w‖ ≤ C

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1.H2 := by
  intro hrem hbdd K _ _ _ E _ G hG hEq z hz1 hz2
  exact hrem G z (hG z hz1) (hbdd K E G hG hEq z hz1 hz2)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R1
