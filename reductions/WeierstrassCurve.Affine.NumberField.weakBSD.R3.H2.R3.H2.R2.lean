import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2
-- Credit: @LiJiaHua1024

/-! Split the quadratic Artin factorization and meromorphic continuation step for
base-changed elliptic curves `A⁄F` over a quadratic extension `F / K` into three
classical number-field signature regimes on the ground field `K`:
H1: totally real ground fields `K` (`IsTotallyReal K`, Hilbert modular /
    Arthur-Clozel base-change regime);
H2: CM ground fields `K` (`¬ IsTotallyReal K` and `IsCMField K`, potential
    automorphy over CM fields);
H3: mixed-signature non-CM ground fields `K` (`¬ IsTotallyReal K` and
    `¬ IsCMField K`). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R2

open scoped Classical WeierstrassCurve.Affine BigOperators
open WeierstrassCurve NumberField

/-- Quadratic Artin factorization and factor continuation over totally real ground fields `K`. -/
def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F) (v : VariableChange F),
    IsTotallyReal K →
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
    let A : Affine K := ⟨0,0,0,a,b⟩
    let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
    A.IsElliptic → D.IsElliptic → ∀ L : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation (v • (A⁄F)) L →
      ∃ (L₁ L₂ : ℂ → ℂ) (S T : Finset ℕ) (c e : ℕ → ℤ),
        let P := fun z : ℂ ↦ ∑ n ∈ S, (c n : ℂ) * Complex.exp (-z * (Real.«log» ((n:ℝ)+1) : ℂ))
        let Q := fun z : ℂ ↦ ∑ n ∈ T, (e n : ℂ) * Complex.exp (-z * (Real.«log» ((n:ℝ)+1) : ℂ))
        HasseWeil.HasMeromorphicContinuation A L₁ ∧
        HasseWeil.HasMeromorphicContinuation D L₂ ∧ P 1 ≠ 0 ∧ Q 1 ≠ 0 ∧
        ∀ z : ℂ, 3/2 < z.«re» →
          P z * (v • (A⁄F)).LSeries z = Q z * (A.LSeries z * D.LSeries z)

/-- Quadratic Artin factorization and factor continuation over CM ground fields `K`. -/
def H2 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F) (v : VariableChange F),
    ¬ IsTotallyReal K → IsCMField K →
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
    let A : Affine K := ⟨0,0,0,a,b⟩
    let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
    A.IsElliptic → D.IsElliptic → ∀ L : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation (v • (A⁄F)) L →
      ∃ (L₁ L₂ : ℂ → ℂ) (S T : Finset ℕ) (c e : ℕ → ℤ),
        let P := fun z : ℂ ↦ ∑ n ∈ S, (c n : ℂ) * Complex.exp (-z * (Real.«log» ((n:ℝ)+1) : ℂ))
        let Q := fun z : ℂ ↦ ∑ n ∈ T, (e n : ℂ) * Complex.exp (-z * (Real.«log» ((n:ℝ)+1) : ℂ))
        HasseWeil.HasMeromorphicContinuation A L₁ ∧
        HasseWeil.HasMeromorphicContinuation D L₂ ∧ P 1 ≠ 0 ∧ Q 1 ≠ 0 ∧
        ∀ z : ℂ, 3/2 < z.«re» →
          P z * (v • (A⁄F)).LSeries z = Q z * (A.LSeries z * D.LSeries z)

/-- Quadratic Artin factorization and factor continuation over mixed-signature non-CM
ground fields `K`. -/
def H3 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F) (v : VariableChange F),
    ¬ IsTotallyReal K → ¬ IsCMField K →
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
    let A : Affine K := ⟨0,0,0,a,b⟩
    let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
    A.IsElliptic → D.IsElliptic → ∀ L : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation (v • (A⁄F)) L →
      ∃ (L₁ L₂ : ℂ → ℂ) (S T : Finset ℕ) (c e : ℕ → ℤ),
        let P := fun z : ℂ ↦ ∑ n ∈ S, (c n : ℂ) * Complex.exp (-z * (Real.«log» ((n:ℝ)+1) : ℂ))
        let Q := fun z : ℂ ↦ ∑ n ∈ T, (e n : ℂ) * Complex.exp (-z * (Real.«log» ((n:ℝ)+1) : ℂ))
        HasseWeil.HasMeromorphicContinuation A L₁ ∧
        HasseWeil.HasMeromorphicContinuation D L₂ ∧ P 1 ≠ 0 ∧ Q 1 ≠ 0 ∧
        ∀ z : ℂ, 3/2 < z.«re» →
          P z * (v • (A⁄F)).LSeries z = Q z * (A.LSeries z * D.LSeries z)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3.H2 := by
  intro htr hcm hmix K F _ _ _ _ _ _ _ _ _ _ a b d t v hdeg hd ht ht2
  dsimp only
  intro hA hD L hL
  classical
  by_cases h1 : IsTotallyReal K
  · exact htr K F a b d t v h1 hdeg hd ht ht2 hA hD L hL
  · by_cases h2 : IsCMField K
    · exact hcm K F a b d t v h1 h2 hdeg hd ht ht2 hA hD L hL
    · exact hmix K F a b d t v h1 h2 hdeg hd ht ht2 hA hD L hL

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R2
