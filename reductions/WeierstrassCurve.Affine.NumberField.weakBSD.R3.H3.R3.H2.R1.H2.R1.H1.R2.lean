import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R1.H1.R2 of step
-- WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Separates the existence of the maximal divisible subgroup of the Tate-Shafarevich group from the
Cassels-Tate square-order property of the 3-torsion in its reduced quotient:
- `H1`: existence of a maximal divisible subgroup `D` inside `E.tateShafarevich` (pure abelian
  group theory).
- `H2`: for that maximal divisible subgroup `D`, the 3-torsion of the nondivisible quotient
  `E.tateShafarevich ⧸ D` has square cardinality.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H1_R2

/-- Existence of the maximal divisible subgroup of the Tate-Shafarevich group. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ D : AddSubgroup E.tateShafarevich,
      (∀ n : ℕ, 0 < n → Function.Surjective (fun x : D => n • x)) ∧
      (∀ B : AddSubgroup E.tateShafarevich,
        (∀ n : ℕ, 0 < n → Function.Surjective (fun x : B => n • x)) → B ≤ D)

/-- The 3-torsion in the quotient by the maximal divisible subgroup has square cardinality. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (D : AddSubgroup E.tateShafarevich),
    (∀ n : ℕ, 0 < n → Function.Surjective (fun x : D => n • x)) →
    (∀ B : AddSubgroup E.tateShafarevich,
      (∀ n : ℕ, 0 < n → Function.Surjective (fun x : B => n • x)) → B ≤ D) →
    IsSquare (Nat.card {x : E.tateShafarevich ⧸ D // (3 : ℕ) • x = 0})

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  obtain ⟨D, hdiv, hmax⟩ := h1 K E
  exact ⟨D, hdiv, hmax, h2 K E D hdiv hmax⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H1_R2
