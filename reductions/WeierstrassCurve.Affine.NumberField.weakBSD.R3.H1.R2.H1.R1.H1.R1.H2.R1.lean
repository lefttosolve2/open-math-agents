import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H1.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the local germ of the weight-two Hasse-Weil functional equation at the central point
`s = 1` by the degree of the base number field `K`:
- `H1`: degree-1 number fields (`[K : ℚ] = 1`), where modularity of elliptic curves over `ℚ`
  directly yields the functional equation with positive conductor and root number `±1`.
- `H2`: higher-degree number fields (`[K : ℚ] ≥ 2`), where automorphy or potential modularity
  over higher-degree fields is needed.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R1_H2_R1

open Set Filter
open scoped Topology

/-- Weight-two functional equation germ at `s = 1` over degree-1 number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (d : ℝ) (G : ℂ → ℂ),
    Module.finrank ℚ K = 1 →
    0 < d → MeromorphicOn G {z | 1 - d < z.«re»} →
    (∀ z : ℂ, 3/2 < z.«re» → G z = E.LSeries z) →
    ∃ (N : ℕ) (w : ℂ), 0 < N ∧ (w = 1 ∨ w = -1) ∧
      let B := fun s : ℂ ↦ Complex.«exp» (-(Complex.«log» (N : ℂ) * (s / 2))) *
        ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K
      G =ᶠ[𝓝[≠] (1 : ℂ)] (fun s : ℂ ↦ w * B s * G (2 - s) / B (2 - s))

/-- Weight-two functional equation germ at `s = 1` over number fields of degree at least 2. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (d : ℝ) (G : ℂ → ℂ),
    2 ≤ Module.finrank ℚ K →
    0 < d → MeromorphicOn G {z | 1 - d < z.«re»} →
    (∀ z : ℂ, 3/2 < z.«re» → G z = E.LSeries z) →
    ∃ (N : ℕ) (w : ℂ), 0 < N ∧ (w = 1 ∨ w = -1) ∧
      let B := fun s : ℂ ↦ Complex.«exp» (-(Complex.«log» (N : ℂ) * (s / 2))) *
        ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K
      G =ᶠ[𝓝[≠] (1 : ℂ)] (fun s : ℂ ↦ w * B s * G (2 - s) / B (2 - s))

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 K _ _ _ E _ d G hd hG hL
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hdeg : Module.finrank ℚ K = 1
  · exact h1 K E d G hdeg hd hG hL
  · have hdeg2 : 2 ≤ Module.finrank ℚ K := by omega
    exact h2 K E d G hdeg2 hd hG hL

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R1_H2_R1
