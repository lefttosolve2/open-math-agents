import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the punctured-germ reflection sign hypothesis for elliptic curves over number fields
by the parity of the Mordell-Weil algebraic rank:
- `H1`: even algebraic rank, where the central reflection sign is `+1`.
- `H2`: odd algebraic rank, where the central reflection sign is `-1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R1

open Filter Topology

/-- Punctured-germ reflection with central sign `+1` for even-rank elliptic curves. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Even (Module.finrank ℤ E.«Point») →
    ∃ u : ℂ → ℂ, ContinuousAt u 1 ∧ u 1 = 1 ∧
      ∀ᶠ z in 𝓝[≠] (1 : ℂ), L (2 - z) = u z * L z

/-- Punctured-germ reflection with central sign `-1` for odd-rank elliptic curves. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Odd (Module.finrank ℤ E.«Point») →
    ∃ u : ℂ → ℂ, ContinuousAt u 1 ∧ u 1 = -1 ∧
      ∀ᶠ z in 𝓝[≠] (1 : ℂ), L (2 - z) = u z * L z

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1.H1 := by
  intro heven_case hodd_case K _ _ _ E _ L hL
  by_cases hpar : Module.finrank ℤ E.«Point» % 2 = 0
  · have heven : Even (Module.finrank ℤ E.«Point») := ⟨Module.finrank ℤ E.«Point» / 2, by omega⟩
    obtain ⟨u, hu, hu1, hfe⟩ := heven_case K E L hL heven
    refine ⟨u, hu, ?_, hfe⟩
    rcases heven with ⟨k, hk⟩
    rw [hu1, hk, pow_add, ← mul_pow]
    have hsq : (-1 : ℂ) * (-1 : ℂ) = 1 := by norm_num
    rw [hsq, one_pow]
  · have hodd : Odd (Module.finrank ℤ E.«Point») := ⟨Module.finrank ℤ E.«Point» / 2, by omega⟩
    obtain ⟨u, hu, hu1, hfe⟩ := hodd_case K E L hL hodd
    refine ⟨u, hu, ?_, hfe⟩
    rcases hodd with ⟨k, hk⟩
    rw [hu1, hk, pow_succ, pow_mul]
    have hsq : (-1 : ℂ) ^ 2 = 1 := by norm_num
    rw [hsq, one_pow, one_mul]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R1
