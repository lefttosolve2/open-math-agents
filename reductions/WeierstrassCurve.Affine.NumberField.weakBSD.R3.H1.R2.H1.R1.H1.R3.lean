import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H1.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits meromorphic continuation of `E.LSeries` to `Re s > 1/2` by the
signature/CM classification of the base number field `K` (orthogonal to R1,
which splits by strip continuation + functional equation germ, and R2, which
splits by exponential sum decay + Mellin transform):
1. Totally real number fields (`IsTotallyReal K`, known by potential modularity).
2. CM number fields (`IsCMField K`, known by potential automorphy).
3. Mixed-signature non-CM number fields (`¬ IsTotallyReal K` and `¬ IsCMField K`).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R3

open NumberField

/-- Meromorphic continuation to `Re s > 1/2` over totally real number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ G : ℂ → ℂ, MeromorphicOn G {z | 1/2 < z.«re»} ∧
      AnalyticOnNhd ℂ G {z | 3/2 < z.«re»} ∧
      ∀ z : ℂ, 3/2 < z.«re» → G z = E.LSeries z

/-- Meromorphic continuation to `Re s > 1/2` over CM number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ G : ℂ → ℂ, MeromorphicOn G {z | 1/2 < z.«re»} ∧
      AnalyticOnNhd ℂ G {z | 3/2 < z.«re»} ∧
      ∀ z : ℂ, 3/2 < z.«re» → G z = E.LSeries z

/-- Meromorphic continuation to `Re s > 1/2` over mixed-signature non-CM number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    ∃ G : ℂ → ℂ, MeromorphicOn G {z | 1/2 < z.«re»} ∧
      AnalyticOnNhd ℂ G {z | 3/2 < z.«re»} ∧
      ∀ z : ℂ, 3/2 < z.«re» → G z = E.LSeries z

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1.H1 := by
  intro hreal hcm hmix K _ _ _ E _
  classical
  by_cases hr : IsTotallyReal K
  · let := hr
    exact hreal K E
  by_cases hc : IsCMField K
  · let := hc
    exact hcm K E
  exact hmix K E hr hc

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R3
