import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R1.H2.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R1.H2
-- Credit: @LiJiaHua1024

/-! Stratify the central reflected-ratio sign test into the three classical
Mordell-Weil rank regimes: rank 0 (where the rank sign is +1), rank 1 (where the
rank sign is -1), and higher rank at least 2. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R3

open Filter
open scoped Topology

/-- For rank-0 elliptic curves over a number field, the reflected central ratio has
positive real part arbitrarily close to the centre. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.«Point» = 0 →
    ∃ᶠ t : ℝ in 𝓝[>] 0, 0 < (L (1 - (t : ℂ)) / L (1 + (t : ℂ))).«re»

/-- For rank-1 elliptic curves over a number field, the reflected central ratio has
negative real part arbitrarily close to the centre. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.«Point» = 1 →
    ∃ᶠ t : ℝ in 𝓝[>] 0, (L (1 - (t : ℂ)) / L (1 + (t : ℂ))).«re» < 0

/-- For elliptic curves of Mordell-Weil rank at least 2 over a number field, the
rank-weighted reflected central ratio has positive real part arbitrarily close to 1. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.«Point» →
    ∃ᶠ t : ℝ in 𝓝[>] 0, 0 < (((-1 : ℂ) ^ (Module.finrank ℤ E.«Point» : ℤ)) *
      (L (1 - (t : ℂ)) / L (1 + (t : ℂ)))).«re»

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _ L hL
  match hr : Module.finrank ℤ E.«Point» with
  | 0 =>
    have hpow : (-1 : ℂ) ^ (Module.finrank ℤ E.«Point» : ℤ) = 1 := by
      rw [hr, Nat.cast_zero, zpow_zero]
    exact (h1 K E L hL hr).mono fun t ht ↦ by
      rw [hpow, one_mul]
      exact ht
  | 1 =>
    have hpow : (-1 : ℂ) ^ (Module.finrank ℤ E.«Point» : ℤ) = -1 := by
      rw [hr, Nat.cast_one, zpow_one]
    exact (h2 K E L hL hr).mono fun t ht ↦ by
      rw [hpow, neg_one_mul, Complex.neg_re, neg_pos]
      exact ht
  | n + 2 =>
    exact h3 K E L hL (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R3
