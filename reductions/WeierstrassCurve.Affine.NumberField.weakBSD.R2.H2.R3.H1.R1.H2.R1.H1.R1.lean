import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R1
import Mathlib

/-! Split the even Mordell-Weil rank central-ratio sign test into the rank-zero case
(where non-vanishing at s = 1 governs the limit) and positive even ranks at least two. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R1_H1_R1

open Filter
open scoped Topology

/-- For curves of Mordell-Weil rank zero, the reflected central ratio has positive real part
arbitrarily close to the center. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.«Point» = 0 →
    ∃ᶠ t : ℝ in 𝓝[>] 0, 0 < (L (1 - (t : ℂ)) / L (1 + (t : ℂ))).«re»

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
  · exact h1 K E L hL h0
  · obtain ⟨k, hk⟩ := he
    have h2ge : 2 ≤ Module.finrank ℤ E.«Point» := by omega
    exact h2 K E L hL ⟨k, hk⟩ h2ge

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R1_H1_R1
