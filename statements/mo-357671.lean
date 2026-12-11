import Mathlib

/-!
# MathOverflow 357671: the algebraic coproduct on Faddeev's Weyl algebra

Source: https://mathoverflow.net/questions/357671
Presentation: Faddeev, Modular Double of Quantum Group, Section 3,
https://arxiv.org/abs/math/9912078, equations (23)–(28) and concluding question 2.
The earlier statement ruled out an algebra homomorphism to the base field
that could serve as a counit. This statement asks whether the coproduct itself extends as an
algebra map into the algebraic tensor square.

The ordered monomial basis can use natural exponents for the algebra generated
by the four Weyl generators, or integer exponents after adjoining their
inverses. Its multiplication is given by commuting the generators into
order using (24)–(25). We test the coproduct identities for the two Cartan
monomials and for the positive generator, in the convention
`Δ(e) = e ⊗ 1 + K ⊗ e`. The opposite convention interchanges the factors.
The sum `w₁ + w₂` is a nonzero scalar multiple of `e` for the stated parameters.
-/

open Module
open scoped TensorProduct

namespace OMA.S_mo_357671

abbrev Degree (Z : Type) := Z ×ₗ (Z ×ₗ (Z ×ₗ Z))

def degree {Z : Type} (a b c d : Z) : Degree Z :=
  toLex (a, toLex (b, toLex (c, d)))

def commutationExponent {Z : Type} (toInt : Z → ℤ) (a b : Degree Z) : ℤ :=
  let a₂ := toInt (ofLex (ofLex a).2).1
  let a₃ := toInt (ofLex (ofLex (ofLex a).2).2).1
  let a₄ := toInt (ofLex (ofLex (ofLex a).2).2).2
  let b₁ := toInt (ofLex b).1
  let b₂ := toInt (ofLex (ofLex b).2).1
  let b₃ := toInt (ofLex (ofLex (ofLex b).2).2).1
  2 * (a₄ * b₁ - a₂ * b₁ - a₃ * b₂ - a₄ * b₃)

def IsWeylBasis {Z A : Type} [AddCommMonoid Z] [Ring A] [Algebra ℂ A]
    (toInt : Z → ℤ) (q : ℂ) (b : Basis (Degree Z) ℂ A) : Prop :=
  b 0 = 1 ∧ ∀ i j, b i * b j = q ^ commutationExponent toInt i j • b (i + j)

def NoCoproduct {Z : Type} [AddCommMonoid Z] [One Z] (toInt : Z → ℤ) : Prop :=
  ∀ (q : ℂ), q ≠ 0 → q ^ 2 ≠ 1 →
    ∀ (A : Type) [Ring A] [Algebra ℂ A] (b : Basis (Degree Z) ℂ A),
      IsWeylBasis toInt q b →
      let w₁ := b (degree 1 0 0 0)
      let w₂ := b (degree 0 1 0 0)
      let w₃ := b (degree 0 0 1 0)
      let w₄ := b (degree 0 0 0 1)
      let K := q⁻¹ • (w₂ * w₃)
      let K' := q⁻¹ • (w₄ * w₁)
      ¬ ∃ δ : A →ₐ[ℂ] A ⊗[ℂ] A,
        δ K = K ⊗ₜ[ℂ] K ∧ δ K' = K' ⊗ₜ[ℂ] K' ∧
        δ (w₁ + w₂) = (w₁ + w₂) ⊗ₜ[ℂ] 1 + K ⊗ₜ[ℂ] (w₁ + w₂)

theorem main : NoCoproduct (fun n : ℕ => (n : ℤ)) ∧ NoCoproduct (id : ℤ → ℤ) := by
  sorry

end OMA.S_mo_357671
