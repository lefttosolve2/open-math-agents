import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H3.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H3
-- Credit: @LiJiaHua1024

/-! Split the quadratic-descent-primitive rank lower bound (`R3.H2.R3.H3`) into three
mathematically distinct regimes:
* `H1`: rank-zero pole exclusion at `s = 1` for descent-primitive curves;
* `H2`: positive-rank lower bound over degree-1 number fields (`F ≃+* ℚ`, where the
  quadratic-descent guard is vacuous);
* `H3`: positive-rank lower bound for descent-primitive curves over number fields of
  degree at least 2. -/

open scoped WeierstrassCurve.Affine
open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H3_R2

/-- Absence of a pole at `s = 1` for rank-zero quadratic-descent-primitive elliptic curves. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (E : Affine F) [E.IsElliptic],
    (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [Algebra K F]
      [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
      (a b d : K) (t : F) (v : VariableChange F),
      Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
      let A : Affine K := ⟨0,0,0,a,b⟩
      let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
      A.IsElliptic → D.IsElliptic → E ≠ v • (A⁄F)) →
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      Module.finrank ℤ E.Point = 0 →
      (0 : WithTop ℤ) ≤ meromorphicOrderAt L 1

/-- Positive-rank weak BSD lower bound over degree-1 number fields (`[F : ℚ] = 1`). -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (E : Affine F) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ F = 1 →
    0 < Module.finrank ℤ E.Point →
    HasseWeil.HasMeromorphicContinuation E L →
    (Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1

/-- Positive-rank weak BSD lower bound for descent-primitive curves over higher-degree fields. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (E : Affine F) [E.IsElliptic],
    (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [Algebra K F]
      [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
      (a b d : K) (t : F) (v : VariableChange F),
      Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
      let A : Affine K := ⟨0,0,0,a,b⟩
      let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
      A.IsElliptic → D.IsElliptic → E ≠ v • (A⁄F)) →
    ∀ L : ℂ → ℂ,
      2 ≤ Module.finrank ℚ F →
      0 < Module.finrank ℤ E.Point →
      HasseWeil.HasMeromorphicContinuation E L →
      (Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3.H3 := by
  intro hRank0 hDeg1 hDeg2 F _ _ _ E _ hprim L hL
  by_cases hr : Module.finrank ℤ E.Point = 0
  · simpa [hr] using hRank0 F E hprim L hL hr
  · have hpos : 0 < Module.finrank ℤ E.Point := Nat.pos_of_ne_zero hr
    have hdpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    by_cases hd : Module.finrank ℚ F = 1
    · exact hDeg1 F E L hd hpos hL
    · exact hDeg2 F E hprim L (by omega) hpos hL

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H3_R2
