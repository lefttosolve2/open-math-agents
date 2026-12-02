import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H1
-- Credit: @LiJiaHua1024

/-! Split the half-plane quadratic Artin factorization by short Weierstrass
coefficient vanishing into the two special CM j-invariant strata (a = 0 for j = 0,
b = 0 for j = 1728) and the generic stratum (a ≠ 0 and b ≠ 0). -/

open scoped Classical WeierstrassCurve.Affine BigOperators
open WeierstrassCurve NumberField IsDedekindDomain

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H1_R2

/-- Quadratic Artin factorization in the convergence half-plane for j = 0 curves (a = 0). -/
def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F),
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
    a = 0 →
    let A : Affine K := ⟨0,0,0,a,b⟩
    let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
    A.IsElliptic → D.IsElliptic →
      ∃ (S T : Finset ℕ) (c e : ℕ → ℤ),
        let P := fun z : ℂ ↦ ∑ n ∈ S, (c n : ℂ) * Complex.«exp» (-z * (Real.«log» ((n:ℝ)+1) : ℂ))
        let Q := fun z : ℂ ↦ ∑ n ∈ T, (e n : ℂ) * Complex.«exp» (-z * (Real.«log» ((n:ℝ)+1) : ℂ))
        P 1 ≠ 0 ∧ Q 1 ≠ 0 ∧ ∀ z : ℂ, 3/2 < z.«re» →
          P z * (A⁄F).LSeries z = Q z * (A.LSeries z * D.LSeries z)

/-- Quadratic Artin factorization in the convergence half-plane for j = 1728 curves (b = 0). -/
def H2 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F),
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
    b = 0 →
    let A : Affine K := ⟨0,0,0,a,b⟩
    let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
    A.IsElliptic → D.IsElliptic →
      ∃ (S T : Finset ℕ) (c e : ℕ → ℤ),
        let P := fun z : ℂ ↦ ∑ n ∈ S, (c n : ℂ) * Complex.«exp» (-z * (Real.«log» ((n:ℝ)+1) : ℂ))
        let Q := fun z : ℂ ↦ ∑ n ∈ T, (e n : ℂ) * Complex.«exp» (-z * (Real.«log» ((n:ℝ)+1) : ℂ))
        P 1 ≠ 0 ∧ Q 1 ≠ 0 ∧ ∀ z : ℂ, 3/2 < z.«re» →
          P z * (A⁄F).LSeries z = Q z * (A.LSeries z * D.LSeries z)

/-- Quadratic Artin factorization in the convergence half-plane for generic curves (a ≠ 0, b ≠ 0). -/
def H3 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F),
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
    a ≠ 0 → b ≠ 0 →
    let A : Affine K := ⟨0,0,0,a,b⟩
    let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
    A.IsElliptic → D.IsElliptic →
      ∃ (S T : Finset ℕ) (c e : ℕ → ℤ),
        let P := fun z : ℂ ↦ ∑ n ∈ S, (c n : ℂ) * Complex.«exp» (-z * (Real.«log» ((n:ℝ)+1) : ℂ))
        let Q := fun z : ℂ ↦ ∑ n ∈ T, (e n : ℂ) * Complex.«exp» (-z * (Real.«log» ((n:ℝ)+1) : ℂ))
        P 1 ≠ 0 ∧ Q 1 ≠ 0 ∧ ∀ z : ℂ, 3/2 < z.«re» →
          P z * (A⁄F).LSeries z = Q z * (A.LSeries z * D.LSeries z)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1.H1 := by
  intro h1 h2 h3 K F _ _ _ _ _ _ _ _ _ _ a b d t hdeg hd ht ht2
  by_cases ha : a = 0
  · exact h1 K F a b d t hdeg hd ht ht2 ha
  · by_cases hb : b = 0
    · exact h2 K F a b d t hdeg hd ht ht2 hb
    · exact h3 K F a b d t hdeg hd ht ht2 ha hb

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H1_R2
