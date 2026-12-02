import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-! Split the odd Mordell-Weil rank central-ratio sign test into rank one (the
Gross-Zagier and Kolyvagin regime) and higher odd ranks at least three. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R1_H2_R1

open Filter
open scoped Topology

/-- For elliptic curves of Mordell-Weil rank 1, the reflected central ratio has
negative real part arbitrarily close to the centre. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.«Point» = 1 →
    ∃ᶠ t : ℝ in 𝓝[>] 0, (L (1 - (t : ℂ)) / L (1 + (t : ℂ))).«re» < 0

/-- For elliptic curves of odd Mordell-Weil rank at least 3, the reflected central
ratio has negative real part arbitrarily close to the centre. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Odd (Module.finrank ℤ E.«Point») →
    3 ≤ Module.finrank ℤ E.«Point» →
    ∃ᶠ t : ℝ in 𝓝[>] 0, (L (1 - (t : ℂ)) / L (1 + (t : ℂ))).«re» < 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL hodd
  by_cases hr : Module.finrank ℤ E.«Point» = 1
  · exact h1 K E L hL hr
  · rcases hodd with ⟨k, hk⟩
    have h3 : 3 ≤ Module.finrank ℤ E.«Point» := by omega
    exact h2 K E L hL ⟨k, hk⟩ h3

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R1_H2_R1
