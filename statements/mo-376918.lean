import Mathlib

/-!
https://mathoverflow.net/questions/376918

Given a spectral expansion of an element in a Euclidean Jordan algebra, what is
the spectral decomposition of multiplication by that element, and how does its
Jordan frame give a basis of the algebra? John answered on MathOverflow using
the Peirce decomposition.

The real bilinear map L sends an element to its multiplication operator. The
unit, commutativity, Jordan identity and symmetry for the inner product are
written explicitly. A frame consists of mutually orthogonal primitive
idempotents summing to the unit. Joint eigenspaces for its multiplication
operators give an orthogonal direct sum, so orthonormal bases of the summands
together form an orthonormal basis of the algebra. In every nonzero summand
the weights are zero, one half or one and sum to one. Thus multiplication by
an element with coefficients λ acts there by one λ or the average of two.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_376918

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def IsPrimitive (L : E →ₗ[ℝ] E →ₗ[ℝ] E) (c : E) : Prop :=
  c ≠ 0 ∧ L c c = c ∧ ∀ a b, L a a = a → L b b = b →
    L a b = 0 → a + b = c → a = 0 ∨ b = 0

def joint {r : ℕ} (L : E →ₗ[ℝ] E →ₗ[ℝ] E) (c : Fin r → E)
    (w : Fin r → ℝ) : Submodule ℝ E :=
  ⨅ i, Module.End.eigenspace (L (c i)) (w i)

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] E →ₗ[ℝ] E) (e : E),
    (∀ a b, L a b = L b a) → (∀ a, L e a = a) →
    (∀ a, Commute (L a) (L (L a a))) → (∀ a, (L a).IsSymmetric) →
    ∀ (r : ℕ) (c : Fin r → E), (∀ i, IsPrimitive L (c i)) →
    (∀ i j, i ≠ j → L (c i) (c j) = 0) → ∑ i, c i = e →
    DirectSum.IsInternal (joint L c) ∧
    (∀ w v, w ≠ v → (joint L c w) ⟂ (joint L c v)) ∧
    (∀ w, joint L c w ≠ ⊥ → (∑ i, w i = 1) ∧
      ∀ i, w i = 0 ∨ w i = 1 / 2 ∨ w i = 1) ∧
    ∀ (coeff w : Fin r → ℝ), joint L c w ≤
      Module.End.eigenspace (L (∑ i, coeff i • c i)) (∑ i, coeff i * w i) := by
  sorry

end OMA.S_mo_376918
