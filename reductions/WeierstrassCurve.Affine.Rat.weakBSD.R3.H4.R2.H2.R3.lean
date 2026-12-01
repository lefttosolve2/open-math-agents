import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2
-- Credit: @LiJiaHua1024

/-! Split the diagonal finite-sum cancellation below the Mordell-Weil rank for
an elliptic curve `E` over `ℚ` into three arithmetic regimes by integrality of
the `j`-invariant (`E.«j».den = 1`) and existence of a nontrivial rational
2-torsion point:
H1: curves with integral `j`-invariant (`E.«j».den = 1`, i.e., potentially good
    reduction everywhere);
H2: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`) possessing a
    nontrivial rational 2-torsion point (where 2-isogeny descent applies);
H3: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`) and trivial
    rational 2-torsion (where full 2-descent applies). -/

open Filter
open scoped BigOperators Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R3

/-- Diagonal finite-sum cancellation below the rank for curves with integral `j`-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    ∀ j < Module.finrank ℤ E.Point, Tendsto (T j) atTop (𝓝 0)

/-- Diagonal finite-sum cancellation below the rank for curves with non-integral `j`-invariant and nontrivial rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    ∀ j < Module.finrank ℤ E.Point, Tendsto (T j) atTop (𝓝 0)

/-- Diagonal finite-sum cancellation below the rank for curves with non-integral `j`-invariant and trivial rational 2-torsion. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    ∀ j < Module.finrank ℤ E.Point, Tendsto (T j) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.H2 := by
  intro h1 h2 h3 E _
  classical
  by_cases hj : E.«j».den = 1
  · exact h1 E hj
  · by_cases h2t : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h2 E hj h2t
    · exact h3 E hj h2t

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R3
