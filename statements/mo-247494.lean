import Mathlib

/-!
Source: https://mathoverflow.net/questions/247494

Given an operator system V in B(H), the question asks if a unitary normalizing
V must also normalize the concrete image of its C-star envelope, or at least
carry it into the concrete injective envelope. The weaker inclusion fails,
which also rules out equality. In the counterexample the chosen projection
fills the center of a square by averaging a fixed pair of opposite corners.
The reflection interchanges the two pairs. Averaging all four corners instead
would give a reflection-invariant range.

An operator system is a unital self-adjoint complex linear subspace. A concrete
injective envelope is specified by a unital completely positive idempotent
fixing V with minimal range among such idempotents on B(H). This is the
projection characterization of the minimal injective extension in B(H).
The question's completely contractive projections are unital because they
fix V, so complete positivity is equivalent here. The C-star envelope is
the intersection of all norm-closed unital star subalgebras of that range
containing V, using the projected product. It is expressed through their
carrier subspaces in B(H).

The reply assumes pointwise commutation of the unitary with V, and does not
settle the stated setwise normalization question.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_247494

open scoped CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def EnvelopeProjection (V : Submodule ℂ A) (p : A →CP A) : Prop :=
  p 1 = 1 ∧ (∀ x, p (p x) = p x) ∧ ∀ x ∈ V, p x = x

def MinimalEnvelope (V : Submodule ℂ A) (p : A →CP A) : Prop :=
  EnvelopeProjection V p ∧
    ∀ q : A →CP A, EnvelopeProjection V q →
      Set.range q ⊆ Set.range p → Set.range p ⊆ Set.range q

def CEnvelope (V : Submodule ℂ A) (p : A →CP A) : Set A :=
  {x ∈ Set.range p | ∀ S : Submodule ℂ A, IsClosed (S : Set A) →
    1 ∈ S → V ≤ S → (S : Set A) ⊆ Set.range p →
    (∀ y ∈ S, star y ∈ S) → (∀ y ∈ S, ∀ z ∈ S, p (y * z) ∈ S) → x ∈ S}

def Conjugate (u : A) (S : Set A) : Set A :=
  (fun x => u * x * star u) '' S

theorem main :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (V : Submodule ℂ (H →L[ℂ] H)), 1 ∈ V → (∀ x ∈ V, star x ∈ V) →
      ∀ p : (H →L[ℂ] H) →CP (H →L[ℂ] H), MinimalEnvelope V p →
      ∀ u : unitary (H →L[ℂ] H), Conjugate (u : H →L[ℂ] H) V = V →
        Conjugate (u : H →L[ℂ] H) (CEnvelope V p) ⊆ Set.range p) := by
  sorry

end OMA.S_mo_247494
