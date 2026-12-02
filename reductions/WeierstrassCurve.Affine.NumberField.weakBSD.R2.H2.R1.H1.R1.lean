import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the partial Euler-product log-sum limit for elliptic curves over number fields
into three disjoint algebraic rank regimes:
- `H1`: Mordell-Weil rank 0, where the normalized partial Euler-product log-sum tends to `0`.
- `H2`: Mordell-Weil rank 1, where the normalized partial Euler-product log-sum tends to `1`.
- `H3`: higher Mordell-Weil rank (`≥ 2`), where the normalized partial Euler-product log-sum
  tends to the algebraic rank.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1_H1_R1

open NumberField IsDedekindDomain Filter Topology

/-- Partial Euler-product log-sum limit for rank-0 elliptic curves over number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℤ E.«Point» = 0 →
    Tendsto (fun X : ℕ =>
      (∑ v ∈ (OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1.finite_primes_to K X).«toFinset»,
        Real.«log» (((E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)).eval₂
          (Int.castRingHom ℝ) ((v.«asIdeal».absNorm : ℝ)⁻¹))) / Real.«log» (Real.«log» X))
      atTop (𝓝 (0 : ℝ))

/-- Partial Euler-product log-sum limit for rank-1 elliptic curves over number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℤ E.«Point» = 1 →
    Tendsto (fun X : ℕ =>
      (∑ v ∈ (OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1.finite_primes_to K X).«toFinset»,
        Real.«log» (((E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)).eval₂
          (Int.castRingHom ℝ) ((v.«asIdeal».absNorm : ℝ)⁻¹))) / Real.«log» (Real.«log» X))
      atTop (𝓝 (1 : ℝ))

/-- Partial Euler-product log-sum limit for higher-rank (`≥ 2`) elliptic curves over number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℤ E.«Point» →
    Tendsto (fun X : ℕ =>
      (∑ v ∈ (OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1.finite_primes_to K X).«toFinset»,
        Real.«log» (((E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)).eval₂
          (Int.castRingHom ℝ) ((v.«asIdeal».absNorm : ℝ)⁻¹))) / Real.«log» (Real.«log» X))
      atTop (𝓝 (Module.finrank ℤ E.«Point» : ℝ))

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1.H1 := by
  intro h1 h2 h3 K _ _ _ E _
  dsimp only
  by_cases hr0 : Module.finrank ℤ E.«Point» = 0
  · rw [hr0, Nat.cast_zero]
    exact h1 K E hr0
  · by_cases hr1 : Module.finrank ℤ E.«Point» = 1
    · rw [hr1, Nat.cast_one]
      exact h2 K E hr1
    · exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1_H1_R1
