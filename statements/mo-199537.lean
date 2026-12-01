import Mathlib

/-!
# Deforming a basis of a polynomial ring

Source: https://mathoverflow.net/questions/199537
Credit: @marcusbuffett

The elementary symmetric functions identify the ring of symmetric functions
with a polynomial ring on countably many generators. A bilinear product over
the two-parameter polynomial ring gives polynomial structure constants in
any integral basis, including the Schur basis. We use the global polynomial
meaning of a deformation and specialize both parameters to zero.
-/

namespace OMA.S_mo_199537

open MvPolynomial

/-- The parameter ring. -/
abbrev Parameters := MvPolynomial (Fin 2) ℤ

/-- Symmetric functions with coefficients in the parameter ring. -/
abbrev SymmetricFunctions := MvPolynomial ℕ Parameters

/-- Specialization to the original coefficient ring. -/
noncomputable def atOrigin : SymmetricFunctions →+* MvPolynomial ℕ ℤ :=
  MvPolynomial.map (MvPolynomial.eval fun _ : Fin 2 => (0 : ℤ))

/-- A commutative polynomial family of unital multiplications with the original special fiber. -/
def Deforms (μ : SymmetricFunctions →ₗ[Parameters] SymmetricFunctions →ₗ[Parameters]
    SymmetricFunctions) : Prop :=
  (∀ x y, μ x y = μ y x) ∧
  (∀ x y z, μ (μ x y) z = μ x (μ y z)) ∧
  (∀ x, μ 1 x = x) ∧
  ∀ x y, atOrigin (μ x y) = atOrigin x * atOrigin y

/-- A polynomial change of basis preserving the unit and multiplication. -/
def Trivializes (μ : SymmetricFunctions →ₗ[Parameters] SymmetricFunctions →ₗ[Parameters]
    SymmetricFunctions) (e : SymmetricFunctions ≃ₗ[Parameters] SymmetricFunctions) : Prop :=
  e 1 = 1 ∧ ∀ x y, e (μ x y) = e x * e y

theorem main :
    (∃ μ, Deforms μ ∧ ¬ ∃ e, Trivializes μ e) ∧
    (∀ μ (e₁ e₂ : SymmetricFunctions ≃ₗ[Parameters] SymmetricFunctions),
      Trivializes μ e₁ → Trivializes μ e₂ →
      (∀ n : ℕ, e₁.symm (X n) = e₂.symm (X n)) → e₁ = e₂) := by
  sorry

end OMA.S_mo_199537
