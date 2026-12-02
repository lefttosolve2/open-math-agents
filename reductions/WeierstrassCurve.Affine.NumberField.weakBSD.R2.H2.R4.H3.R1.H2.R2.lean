import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H3.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H3.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the positive finite-order rank bound `m ≤ finrank ℤ E.«Point»` into the two classical
analytic-rank regimes:
- `H1`: analytic rank one (`meromorphicOrderAt L 1 = 1`), where Heegner-point methods produce
  a nontorsion rational point (`1 ≤ finrank ℤ E.«Point»`).
- `H2`: higher analytic rank (`2 ≤ m`), where higher-rank methods are needed to certify
  `m ≤ finrank ℤ E.«Point»`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1_H2_R2

/-- Analytic rank one implies positive Mordell-Weil rank. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = ((1 : ℤ) : WithTop ℤ) →
    1 ≤ Module.finrank ℤ E.«Point»

/-- Higher analytic rank (`2 ≤ m`) implies `m ≤ (Module.finrank ℤ E.«Point» : ℤ)`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, 2 ≤ m → meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    m ≤ (Module.finrank ℤ E.«Point» : ℤ)

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL m hm hord
  by_cases hm1 : m = 1
  · subst hm1
    have hr : 1 ≤ Module.finrank ℤ E.«Point» := h1 K E L hL hord
    exact_mod_cast hr
  · have hm2 : 2 ≤ m := by omega
    exact h2 K E L hL m hm2 hord

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1_H2_R2
