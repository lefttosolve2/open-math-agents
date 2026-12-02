import Mathlib

open scoped TensorProduct

namespace OMA.S_mo_514659

/-- The algebraic tensors having a finite representation of projective cost
at most r. -/
def HasProjectiveCostLE {B : Type*} [NonUnitalNormedCommRing B] [NormedSpace ℂ B]
    (z : B ⊗[ℂ] B) (r : ℝ) : Prop :=
  ∃ (n : ℕ) (u v : Fin n → B),
    z = ∑ i, u i ⊗ₜ[ℂ] v i ∧ (∑ i, ‖u i‖ * ‖v i‖) ≤ r

/-- A metric approximate diagonal, expressed through finite tensor
representations with arbitrarily small slack in the projective norm. -/
def HasMetricApproximateDiagonal (B : Type*) [NonUnitalNormedCommRing B] [NormedSpace ℂ B] :
    Prop :=
  ∀ (F : Finset B) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (u v : Fin n → B),
      (∑ i, ‖u i‖ * ‖v i‖) ≤ 1 + ε ∧
      ∀ b ∈ F, ‖(∑ i, u i * v i) * b - b‖ < ε ∧
        HasProjectiveCostLE
          ((∑ i, (b * u i) ⊗ₜ[ℂ] v i) - ∑ i, u i ⊗ₜ[ℂ] (v i * b)) ε

universe u

/-- The first assertion of Read's Conjecture 9.2, discussed in the
MathOverflow question on subalgebras of amenable algebras.
Source: https://mathoverflow.net/questions/514659
Reference: https://doi.org/10.4064/sm-140-3-199-212 -/
theorem main :
    ∀ (A : Type u) [NonUnitalNormedCommRing A] [NormedSpace ℂ A]
      [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A],
      (∀ a : A, IsQuasiregular a) →
      ∃ (B : Type u) (_ : NonUnitalNormedCommRing B) (_ : NormedSpace ℂ B)
          (_ : IsScalarTower ℂ B B) (_ : SMulCommClass ℂ B B) (_ : CompleteSpace B),
        (∀ b : B, IsQuasiregular b) ∧ HasMetricApproximateDiagonal B ∧
        ∃ f : A →L[ℂ] B, (∀ a b, f (a * b) = f a * f b) ∧
          ∀ a, ‖f a‖ = ‖a‖ := by
  sorry

end OMA.S_mo_514659
