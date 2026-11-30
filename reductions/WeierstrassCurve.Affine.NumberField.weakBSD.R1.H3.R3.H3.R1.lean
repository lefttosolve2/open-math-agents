import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R3.H3.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R3.H3
-- Credit: @LiJiaHua1024

/-! Split the 2-power Selmer corank lower bound (analytic rank `a` lower-bounds
the 2-infinity Selmer growth exponent over a number field `K`) by the analytic
rank trichotomy `a = 0`, `a = 1`, `2 ≤ a`:
H1: analytic rank 0 (reduces to elementary monotonicity of 2-power Selmer
    groups, directly provable without L-function special values);
H2: analytic rank 1 (the Heegner-point, Gross-Zagier, Kolyvagin, and
    Yuan-Zhang-Zhang regime producing an infinite-order point and Selmer growth
    by a factor of at least 2);
H3: analytic rank at least 2 (the genuinely open higher-rank BSD frontier where
    no general construction of independent Selmer classes is known). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3_H3_R1

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
  IsDedekindDomain TopRep ContRepresentation
open scoped Classical

/-- Lower bound on 2-power Selmer growth in analytic rank 0. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → a = 0 →
    let c := fun (z : cocycles E.galoisRepresentation 1) (σ : Field.absoluteGaloisGroup K) ↦
      ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ
    let Sel := fun (n : ℕ) (z : cocycles E.galoisRepresentation 1) ↦
      (∀ σ, 2 ^ n • c z σ = 0) ∧ π E.galoisRepresentation 1 z ∈ E.tateShafarevich
    let R := fun (n : ℕ) (z w : cocycles E.galoisRepresentation 1) ↦
      ∃ T : E.galoisRepresentation, 2 ^ n • T = 0 ∧
        ∀ σ, c z σ - c w σ = E.galoisRepresentation.ρ σ T - T
    let Reps := fun (n : ℕ) (F : Finset (cocycles E.galoisRepresentation 1)) ↦
      (∀ z ∈ F, Sel n z) ∧ (∀ z, Sel n z → ∃ w ∈ F, R n z w) ∧
        ∀ z ∈ F, ∀ w ∈ F, R n z w → z = w
    ∃ N, ∀ n, N ≤ n → ∃ F G, Reps n F ∧ Reps (n + 1) G ∧ 2 ^ a * F.card ≤ G.card

/-- Lower bound on 2-power Selmer growth in analytic rank 1. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → a = 1 →
    let c := fun (z : cocycles E.galoisRepresentation 1) (σ : Field.absoluteGaloisGroup K) ↦
      ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ
    let Sel := fun (n : ℕ) (z : cocycles E.galoisRepresentation 1) ↦
      (∀ σ, 2 ^ n • c z σ = 0) ∧ π E.galoisRepresentation 1 z ∈ E.tateShafarevich
    let R := fun (n : ℕ) (z w : cocycles E.galoisRepresentation 1) ↦
      ∃ T : E.galoisRepresentation, 2 ^ n • T = 0 ∧
        ∀ σ, c z σ - c w σ = E.galoisRepresentation.ρ σ T - T
    let Reps := fun (n : ℕ) (F : Finset (cocycles E.galoisRepresentation 1)) ↦
      (∀ z ∈ F, Sel n z) ∧ (∀ z, Sel n z → ∃ w ∈ F, R n z w) ∧
        ∀ z ∈ F, ∀ w ∈ F, R n z w → z = w
    ∃ N, ∀ n, N ≤ n → ∃ F G, Reps n F ∧ Reps (n + 1) G ∧ 2 ^ a * F.card ≤ G.card

/-- Lower bound on 2-power Selmer growth in analytic rank at least 2. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    let c := fun (z : cocycles E.galoisRepresentation 1) (σ : Field.absoluteGaloisGroup K) ↦
      ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ
    let Sel := fun (n : ℕ) (z : cocycles E.galoisRepresentation 1) ↦
      (∀ σ, 2 ^ n • c z σ = 0) ∧ π E.galoisRepresentation 1 z ∈ E.tateShafarevich
    let R := fun (n : ℕ) (z w : cocycles E.galoisRepresentation 1) ↦
      ∃ T : E.galoisRepresentation, 2 ^ n • T = 0 ∧
        ∀ σ, c z σ - c w σ = E.galoisRepresentation.ρ σ T - T
    let Reps := fun (n : ℕ) (F : Finset (cocycles E.galoisRepresentation 1)) ↦
      (∀ z ∈ F, Sel n z) ∧ (∀ z, Sel n z → ∃ w ∈ F, R n z w) ∧
        ∀ z ∈ F, ∀ w ∈ F, R n z w → z = w
    ∃ N, ∀ n, N ≤ n → ∃ F G, Reps n F ∧ Reps (n + 1) G ∧ 2 ^ a * F.card ≤ G.card

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3.H3 := by
  intro h0 h1 h2 K _ _ _ E _ L a hL ha
  by_cases ha0 : a = 0
  · exact h0 K E L a hL ha ha0
  · by_cases ha1 : a = 1
    · exact h1 K E L a hL ha ha1
    · exact h2 K E L a hL ha (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3_H3_R1
