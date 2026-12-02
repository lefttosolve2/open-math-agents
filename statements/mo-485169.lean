import Mathlib

namespace OMA.S_mo_485169

open scoped TensorProduct BigOperators

universe u

variable {A : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]

/-- A finite tensor decomposition certifying a strict upper bound on the
projective tensor norm. -/
def HasProjectiveBound (z : A ⊗[ℂ] A) (ε : ℝ) : Prop :=
  ∃ (n : ℕ) (x y : Fin n → A),
    z = (∑ i, x i ⊗ₜ[ℂ] y i) ∧ (∑ i, ‖x i‖ * ‖y i‖) < ε

/-- Finite-set form of the bounded symmetric approximate diagonal condition.
Algebraic tensors suffice by density, and symmetrization preserves them. -/
def SymmetricallyAmenable (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A] :
    Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (F : List A) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (x y : Fin n → A),
      (∑ i, ‖x i‖ * ‖y i‖) ≤ C ∧
      (∑ i, x i ⊗ₜ[ℂ] y i) = (∑ i, y i ⊗ₜ[ℂ] x i) ∧
      ∀ a ∈ F,
        HasProjectiveBound
          ((∑ i, (a * x i) ⊗ₜ[ℂ] y i) - (∑ i, x i ⊗ₜ[ℂ] (y i * a))) ε ∧
        ‖(∑ i, x i * y i) * a - a‖ < ε

/-- Are reflexive symmetrically amenable Banach algebras finite-dimensional?
Source: https://mathoverflow.net/questions/485169 -/
theorem main : ∀ (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A],
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ A) →
    SymmetricallyAmenable A → FiniteDimensional ℂ A := by
  sorry

end OMA.S_mo_485169
