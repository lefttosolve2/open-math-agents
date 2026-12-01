import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2
-- Credit: @LiJiaHua1024

/-! Split the parity-filtered central cancellation estimate by conductor
divisibility at the wild primes 2 and 3:
H1: even conductor (`2 ∣ N`, bad reduction at the wild prime 2);
H2: odd conductor divisible by 3 (`¬ 2 ∣ N ∧ 3 ∣ N`, good at 2 and bad at 3);
H3: conductor coprime to 6 (`¬ 2 ∣ N ∧ ¬ 3 ∣ N`, good reduction at both 2 and 3). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H2_R2

open Filter
open scoped BigOperators Topology

/-- Parity-filtered central cancellation for curves with even conductor. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ) (N e : ℕ),
    2 ∣ N → HasseWeil.HasAnalyticContinuation E F → 0 < N → e < 2 →
    let B (z : ℂ) := Complex.exp (Complex.log (N : ℂ) * (z / 2)) * (Complex.Gammaℂ z / 2) * F z
    ((fun z ↦ B (2 - z)) =ᶠ[𝓝 1] fun z ↦ (-1 : ℂ) ^ e * B z) →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    ∀ j < Module.finrank ℤ E.Point, j % 2 = e → Tendsto (T j) atTop (𝓝 0)

/-- Parity-filtered central cancellation for curves with odd conductor divisible by 3. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ) (N e : ℕ),
    ¬ 2 ∣ N → 3 ∣ N → HasseWeil.HasAnalyticContinuation E F → 0 < N → e < 2 →
    let B (z : ℂ) := Complex.exp (Complex.log (N : ℂ) * (z / 2)) * (Complex.Gammaℂ z / 2) * F z
    ((fun z ↦ B (2 - z)) =ᶠ[𝓝 1] fun z ↦ (-1 : ℂ) ^ e * B z) →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    ∀ j < Module.finrank ℤ E.Point, j % 2 = e → Tendsto (T j) atTop (𝓝 0)

/-- Parity-filtered central cancellation for curves with conductor coprime to 6. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ) (N e : ℕ),
    ¬ 2 ∣ N → ¬ 3 ∣ N → HasseWeil.HasAnalyticContinuation E F → 0 < N → e < 2 →
    let B (z : ℂ) := Complex.exp (Complex.log (N : ℂ) * (z / 2)) * (Complex.Gammaℂ z / 2) * F z
    ((fun z ↦ B (2 - z)) =ᶠ[𝓝 1] fun z ↦ (-1 : ℂ) ^ e * B z) →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    ∀ j < Module.finrank ℤ E.Point, j % 2 = e → Tendsto (T j) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1.H2 := by
  intro h1 h2 h3 E _ F N e hF hN he
  classical
  by_cases h2N : 2 ∣ N
  · exact h1 E F N e h2N hF hN he
  · by_cases h3N : 3 ∣ N
    · exact h2 E F N e h2N h3N hF hN he
    · exact h3 E F N e h2N h3N hF hN he

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H2_R2
