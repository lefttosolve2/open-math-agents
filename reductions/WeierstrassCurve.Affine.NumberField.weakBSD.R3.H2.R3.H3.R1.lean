import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H3.R1 of non-quadratic-twist rank lower bound
-- Credit: @meat-daemon-404
-- Stratifies algebraic rank <= analytic rank for non-quadratic-twist curves into rank 0 (H1), rank 1 (H2), and rank >= 2 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H3_R1

open WeierstrassCurve

def IsNotQuadraticBaseChange (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (E : Affine F) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F) (v : VariableChange F),
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t ^ 2 = algebraMap K F d →
    let A : Affine K := ⟨0, 0, 0, a, b⟩
    let D : Affine K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
    A.IsElliptic → D.IsElliptic → E ≠ v • (A⁄F)

-- H1: Rank 0 non-quadratic-twist curves have meromorphic order >= 0 at s = 1.
def H1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (E : Affine F) [E.IsElliptic],
    IsNotQuadraticBaseChange F E →
    Module.finrank ℤ E.Point = 0 →
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      (0 : WithTop ℤ) ≤ meromorphicOrderAt L 1

-- H2: Rank 1 non-quadratic-twist curves have meromorphic order >= 1 at s = 1.
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (E : Affine F) [E.IsElliptic],
    IsNotQuadraticBaseChange F E →
    Module.finrank ℤ E.Point = 1 →
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      (1 : WithTop ℤ) ≤ meromorphicOrderAt L 1

-- H3: Rank >= 2 non-quadratic-twist curves have meromorphic order >= algebraic rank at s = 1.
def H3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (E : Affine F) [E.IsElliptic],
    IsNotQuadraticBaseChange F E →
    2 ≤ Module.finrank ℤ E.Point →
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      (Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3.H3 := by
  intro h1 h2 h3 F _ _ _ E _ hnt L hL
  by_cases hr0 : Module.finrank ℤ E.Point = 0
  · rw [hr0]; simpa using h1 F E hnt hr0 L hL
  by_cases hr1 : Module.finrank ℤ E.Point = 1
  · rw [hr1]; simpa using h2 F E hnt hr1 L hL
  exact h3 F E hnt (by omega) L hL

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H3_R1
