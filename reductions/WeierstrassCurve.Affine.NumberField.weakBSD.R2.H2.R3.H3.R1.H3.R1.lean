import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3.R1.H3.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits the higher-order BSD rank bound (`rank E(K) <= a + 1` for analytic order `a >= 2`)
into three analytic-rank regimes:
- `H1`: analytic order `a = 2`.
- `H2`: analytic order `a = 3`.
- `H3`: analytic order `a >= 4`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1_H3_R1

/-- Analytic rank 2 regime (`a = 2`): `rank E(K) <= a + 1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → a = 2 →
      (Module.finrank ℤ E.«Point» : ℤ) ≤ a + 1

/-- Analytic rank 3 regime (`a = 3`): `rank E(K) <= a + 1`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → a = 3 →
      (Module.finrank ℤ E.«Point» : ℤ) ≤ a + 1

/-- Analytic rank at least 4 regime (`4 <= a`): `rank E(K) <= a + 1`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → (4 : ℤ) ≤ a →
      (Module.finrank ℤ E.«Point» : ℤ) ≤ a + 1

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1.H3 := by
  intro h2 h3 h4 K _ _ _ E _ L hL a ha hge2
  by_cases ha2 : a = 2
  · exact h2 K E L hL a ha ha2
  · by_cases ha3 : a = 3
    · exact h3 K E L hL a ha ha3
    · exact h4 K E L hL a ha (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1_H3_R1
