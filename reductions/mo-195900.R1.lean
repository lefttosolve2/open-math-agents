import OMAStatements.S_mo_195900
import Mathlib

namespace OMA.R_mo_195900_R1

open OMA.S_mo_195900

private theorem eqOfConjEq {R : Type} [Monoid R] (u : Rˣ) {p e : R}
    (hp : (u : R) * e * (↑u⁻¹ : R) = p) : (↑u⁻¹ : R) * p * (u : R) = e := by
  rw [← hp]
  simp [mul_assoc]

/-- Pimsner–Voiculescu projectionlessness for the reduced free group algebra. -/
def H1 : Prop :=
  ∀ p : ReducedFreeGroupAlgebra, IsSelfAdjoint p → p * p = p → p = 0 ∨ p = 1

/-- Every idempotent is similar by a unit to a self-adjoint element. -/
def H2 : Prop :=
  ∀ e : ReducedFreeGroupAlgebra, e * e = e →
    ∃ u : ReducedFreeGroupAlgebraˣ,
      IsSelfAdjoint ((u : ReducedFreeGroupAlgebra) * e * (↑u⁻¹ : ReducedFreeGroupAlgebra))

/-- A disconnected spectrum yields a nontrivial Riesz idempotent. -/
def H3 : Prop :=
  ∀ a : ReducedFreeGroupAlgebra, ¬ IsConnected (spectrum ℂ a) →
    ∃ e : ReducedFreeGroupAlgebra, e * e = e ∧ e ≠ 0 ∧ e ≠ 1

/-- The spectral subsets of the complex plane are locally path connected. -/
def H4 : Prop :=
  ∀ a : ReducedFreeGroupAlgebra, LocallyPathConnectedSpace (spectrum ℂ a)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_195900.main := by
  intro h₁ h₂ h₃ h₄ a
  have hconn : IsConnected (spectrum ℂ a) := by
    by_contra hdisc
    obtain ⟨e, he, hzero, hone⟩ := h₃ a hdisc
    obtain ⟨u, hu⟩ := h₂ e he
    let p : ReducedFreeGroupAlgebra := (u : ReducedFreeGroupAlgebra) * e *
      (↑u⁻¹ : ReducedFreeGroupAlgebra)
    have hp : p * p = p := by
      dsimp [p]
      simp only [mul_assoc, Units.inv_mul_cancel_left, ← mul_assoc e e, he]
    rcases h₁ p hu hp with hp0 | hp1
    · apply hzero
      have h := eqOfConjEq u hp0
      simpa using h.symm
    · apply hone
      have h := eqOfConjEq u hp1
      simpa using h.symm
  let : LocallyPathConnectedSpace (spectrum ℂ a) := h₄ a
  exact isPathConnected_iff_pathConnectedSpace.mpr
    (pathConnectedSpace_iff_connectedSpace.mpr (isConnected_iff_connectedSpace.mp hconn))

end OMA.R_mo_195900_R1
