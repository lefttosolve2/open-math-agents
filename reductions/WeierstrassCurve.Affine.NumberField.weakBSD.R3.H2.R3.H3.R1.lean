import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H3.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H3
-- Credit: @LiJiaHua1024

/-! Split the BSD rank lower bound (`Module.finrank ℤ E.Point ≤ meromorphicOrderAt L 1`)
for quadratic-descent-primitive elliptic curves over a number field `F` by the
archimedean signature of `F` into three arithmetic regimes:
H1: totally real number fields (where Hilbert modular forms, modularity over `ℚ`
    and real quadratic fields, and totally real potential automorphy apply);
H2: CM number fields (where the 10-author CM potential automorphy theorem and
    anticyclotomic Euler-system methods apply);
H3: mixed-signature non-CM number fields (the genuinely open frontier outside
    both totally real and CM potential automorphy). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H3_R1

open NumberField WeierstrassCurve
open scoped WeierstrassCurve.Affine

/-- BSD rank lower bound for quadratic-descent-primitive curves over totally real number fields. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] [IsTotallyReal F]
    (E : Affine F) [E.IsElliptic],
    (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [Algebra K F]
      [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
      (a b d : K) (t : F) (v : VariableChange F),
      Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t ^ 2 = algebraMap K F d →
      let A : Affine K := ⟨0, 0, 0, a, b⟩
      let D : Affine K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
      A.IsElliptic → D.IsElliptic → E ≠ v • (A⁄F)) →
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      (Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1

/-- BSD rank lower bound for quadratic-descent-primitive curves over CM number fields. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] [IsCMField F]
    (E : Affine F) [E.IsElliptic],
    (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [Algebra K F]
      [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
      (a b d : K) (t : F) (v : VariableChange F),
      Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t ^ 2 = algebraMap K F d →
      let A : Affine K := ⟨0, 0, 0, a, b⟩
      let D : Affine K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
      A.IsElliptic → D.IsElliptic → E ≠ v • (A⁄F)) →
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      (Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1

/-- BSD rank lower bound for quadratic-descent-primitive curves over mixed-signature non-CM fields. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (E : Affine F) [E.IsElliptic],
    ¬ IsTotallyReal F → ¬ IsCMField F →
    (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [Algebra K F]
      [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
      (a b d : K) (t : F) (v : VariableChange F),
      Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t ^ 2 = algebraMap K F d →
      let A : Affine K := ⟨0, 0, 0, a, b⟩
      let D : Affine K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
      A.IsElliptic → D.IsElliptic → E ≠ v • (A⁄F)) →
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      (Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3.H3 := by
  intro hreal hcm hmixed F _ _ _ E _ hprim L hL
  classical
  by_cases hr : IsTotallyReal F
  · let := hr
    exact hreal F E hprim L hL
  · by_cases hc : IsCMField F
    · let := hc
      exact hcm F E hprim L hL
    · exact hmixed F E hr hc hprim L hL

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H3_R1
