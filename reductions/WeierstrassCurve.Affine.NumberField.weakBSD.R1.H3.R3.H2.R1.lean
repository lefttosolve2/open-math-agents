import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R3.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R3.H2
-- Credit: @LiJiaHua1024

/-! Split the 2-power Selmer corank upper bound (analytic rank is a natural
number upper-bounding the 2-infinity Selmer growth exponent) over a number
field `K` by the archimedean signature of `K` into three arithmetic regimes:
H1: totally real number fields (where modularity over `ℚ` and real quadratic
    fields, Hilbert modular forms, and totally real potential automorphy apply);
H2: CM number fields (where the 10-author CM potential automorphy theorem and
    anticyclotomic Euler-system upper bounds apply);
H3: mixed-signature non-CM number fields (the genuinely open frontier outside
    both totally real and CM potential automorphy). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3_H2_R1

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
  IsDedekindDomain TopRep ContRepresentation
open scoped Classical

/-- Upper bound on 2-power Selmer growth over totally real number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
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
    ∃ a : ℕ, meromorphicOrderAt L 1 = a ∧
      ∃ N, ∀ n, N ≤ n → ∃ F G, Reps n F ∧ Reps (n + 1) G ∧ G.card ≤ 2 ^ a * F.card

/-- Upper bound on 2-power Selmer growth over CM number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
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
    ∃ a : ℕ, meromorphicOrderAt L 1 = a ∧
      ∃ N, ∀ n, N ≤ n → ∃ F G, Reps n F ∧ Reps (n + 1) G ∧ G.card ≤ 2 ^ a * F.card

/-- Upper bound on 2-power Selmer growth over mixed-signature non-CM number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ¬ IsTotallyReal K → ¬ IsCMField K →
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
    ∃ a : ℕ, meromorphicOrderAt L 1 = a ∧
      ∃ N, ∀ n, N ≤ n → ∃ F G, Reps n F ∧ Reps (n + 1) G ∧ G.card ≤ 2 ^ a * F.card

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3.H2 := by
  intro hreal hcm hmixed K _ _ _ E _ L hL
  classical
  by_cases hr : IsTotallyReal K
  · let := hr
    exact hreal K E L hL
  · by_cases hc : IsCMField K
    · let := hc
      exact hcm K E L hL
    · exact hmixed K E L hL hr hc

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3_H2_R1
