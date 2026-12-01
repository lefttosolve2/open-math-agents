import Mathlib

open Matrix

/-!
MathOverflow 243099 asks about undamped Newton for an inverse matrix equal to a
linear combination of diagonal-left and symmetric-right matrix products.
A solvable two-summand example has regular starting and solution Jacobians, but the
first Newton iterate from the identity is singular.
See https://mathoverflow.net/questions/243099/.
-/

namespace OMA.S_mo_243099

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def Diagonal (D : Mat) : Prop := ∀ i j, i ≠ j → D i j = 0

def linearPart (D₀ D₁ A₀ A₁ Y : Mat) : Mat :=
  D₀ * Y * A₀ + D₁ * Y * A₁

/-- The negative derivative of (X^{-1}-L(X)), with (P=X^{-1}). -/
def linearized (D₀ D₁ A₀ A₁ P : Mat) : Mat →ₗ[ℝ] Mat where
  toFun Y := P*Y*P + linearPart D₀ D₁ A₀ A₁ Y
  map_add' X Y := by
    simp only [linearPart, mul_add, add_mul]
    abel
  map_smul' c X := by
    simp only [linearPart, mul_smul_comm, smul_mul_assoc, smul_add, RingHom.id_apply]

theorem main :
    (∃ (D₀ D₁ A₀ A₁ X Y : Mat),
      Diagonal D₀ ∧ Diagonal D₁ ∧ A₀.IsSymm ∧ A₁.IsSymm ∧
      X.PosDef ∧ IsUnit X.det ∧ X⁻¹ = linearPart D₀ D₁ A₀ A₁ X ∧
      Function.Bijective (linearized D₀ D₁ A₀ A₁ X⁻¹) ∧
      Function.Bijective (linearized D₀ D₁ A₀ A₁ (1:Mat)) ∧
      linearized D₀ D₁ A₀ A₁ (1:Mat) Y = (2:ℝ) • (1:Mat) ∧ Y.det = 0) ∧
    (∀ D₀ D₁ A₀ A₁ X Z : Mat, IsUnit X.det →
      (X⁻¹-linearPart D₀ D₁ A₀ A₁ X - linearized D₀ D₁ A₀ A₁ X⁻¹ (Z-X) = 0 ↔
        linearized D₀ D₁ A₀ A₁ X⁻¹ Z = (2:ℝ) • X⁻¹)) ∧
    (∀ D₀ D₁ A₀ A₁ X R Z : Mat, IsUnit X.det → IsUnit R.det →
      R⁻¹ = linearPart D₀ D₁ A₀ A₁ R →
      linearized D₀ D₁ A₀ A₁ X⁻¹ Z = (2:ℝ) • X⁻¹ →
      linearized D₀ D₁ A₀ A₁ X⁻¹ (Z-R) =
        -(X⁻¹ * (X-R) * R⁻¹ * (X-R) * X⁻¹)) := by
  sorry

end OMA.S_mo_243099
