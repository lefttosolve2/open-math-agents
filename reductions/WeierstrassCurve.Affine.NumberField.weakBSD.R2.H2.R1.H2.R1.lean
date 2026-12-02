import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the analytic transfer from the partial Euler-product log-sum exponent to the dyadic
behavior of a Hasse-Weil meromorphic continuation near `s = 1` into two components:
- `H1`: non-vanishing of `L` along the dyadic sequence `1 + 2^(-n)` approaching `s = 1`.
- `H2`: dyadic logarithmic decay rate matching `-c` whenever the normalized partial
  Euler-product log-sum tends to `c`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1_H2_R1

open NumberField IsDedekindDomain Filter Topology

/-- Non-vanishing of a Hasse-Weil meromorphic continuation along the dyadic sequence
approaching `s = 1` from the right. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ᶠ n : ℕ in atTop, L (1 + (1 / 2 : ℂ) ^ n) ≠ 0

/-- Analytic transfer from the partial Euler-product log-sum exponent `c` to the dyadic
logarithmic decay rate `-c` of a Hasse-Weil meromorphic continuation near `s = 1`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ c : ℝ,
      Tendsto (fun X : ℕ =>
        (∑ v ∈ (OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1.finite_primes_to K X).«toFinset»,
          Real.«log» (((E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)).eval₂
            (Int.castRingHom ℝ) ((v.«asIdeal».absNorm : ℝ)⁻¹))) / Real.«log» (Real.«log» X))
        atTop (𝓝 c) →
      Tendsto (fun n : ℕ => Real.«log» ‖L (1 + (1 / 2 : ℂ) ^ n)‖ / ((n : ℝ) * Real.«log» 2))
        atTop (𝓝 (-c))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  dsimp only
  intro c hc
  exact ⟨h1 K E L hL, h2 K E L hL c hc⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1_H2_R1
