import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R1
import Mathlib

/-! Separate the rank-zero case from the positive even-rank case for the reflected central
ratio. When the Mordell-Weil rank is zero, continuity and non-vanishing of the Hasse-Weil
L-function at s = 1 force the ratio L(1 - t) / L(1 + t) to tend to 1 as t approaches 0 from
above, giving positive real part on a right neighborhood of 0. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R1_H1_R1

open Filter
open scoped Topology

/-- For curves of Mordell-Weil rank zero, any meromorphic continuation of the Hasse-Weil
L-function is continuous and non-vanishing at the central point s = 1. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.«Point» = 0 →
    ContinuousAt L 1 ∧ L 1 ≠ 0

/-- For curves of positive even Mordell-Weil rank (at least 2), the reflected central ratio
has positive real part arbitrarily close to the center. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Even (Module.finrank ℤ E.«Point») →
    2 ≤ Module.finrank ℤ E.«Point» →
    ∃ᶠ t : ℝ in 𝓝[>] 0, 0 < (L (1 - (t : ℂ)) / L (1 + (t : ℂ))).«re»

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _ L hL he
  rcases Nat.eq_zero_or_pos (Module.finrank ℤ E.«Point») with h0 | hpos
  · obtain ⟨hcont, hne⟩ := h1 K E L hL h0
    have hcont_sub : ContinuousAt L ((1 : ℂ) - ((0 : ℝ) : ℂ)) := by
      simpa only [Complex.ofReal_zero, sub_zero] using hcont
    have hcont_add : ContinuousAt L ((1 : ℂ) + ((0 : ℝ) : ℂ)) := by
      simpa only [Complex.ofReal_zero, add_zero] using hcont
    have hsub : ContinuousAt (fun t : ℝ ↦ (1 : ℂ) - (t : ℂ)) 0 :=
      continuousAt_const.«sub» Complex.continuous_ofReal.continuousAt
    have hadd : ContinuousAt (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ)) 0 :=
      continuousAt_const.«add» Complex.continuous_ofReal.continuousAt
    have hnum : ContinuousAt (fun t : ℝ ↦ L (1 - (t : ℂ))) 0 :=
      hcont_sub.comp hsub
    have hden : ContinuousAt (fun t : ℝ ↦ L (1 + (t : ℂ))) 0 :=
      hcont_add.comp hadd
    have hne_add : L ((1 : ℂ) + ((0 : ℝ) : ℂ)) ≠ 0 := by
      simpa only [Complex.ofReal_zero, add_zero] using hne
    have hdiv : ContinuousAt (fun t : ℝ ↦ L (1 - (t : ℂ)) / L (1 + (t : ℂ))) 0 :=
      hnum.«div» hden hne_add
    have hre : ContinuousAt (fun t : ℝ ↦ (L (1 - (t : ℂ)) / L (1 + (t : ℂ))).«re») 0 :=
      Complex.continuous_re.continuousAt.comp hdiv
    have hval : 0 < (L (1 - ((0 : ℝ) : ℂ)) / L (1 + ((0 : ℝ) : ℂ))).«re» := by
      rw [Complex.ofReal_zero, sub_zero, add_zero, div_self hne, Complex.«one_re»]
      exact zero_lt_one
    have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < (L (1 - (t : ℂ)) / L (1 + (t : ℂ))).«re» :=
      hre.eventually (eventually_gt_nhds hval)
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  · obtain ⟨k, hk⟩ := he
    have h2ge : 2 ≤ Module.finrank ℤ E.«Point» := by omega
    exact h2 K E L hL ⟨k, hk⟩ h2ge

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R1_H1_R1
