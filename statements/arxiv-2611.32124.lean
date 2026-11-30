import Mathlib

/-!
# Commutativity of partial-difference convolution

Source: https://arxiv.org/abs/2611.32124, Proposition 1, by Péter P. Pálfy.

A partial difference is defined for an element and a second element
below it. The convolution on functions with locally finite support is
commutative exactly when difference from a fixed element maps its
principal ideal to itself and is involutive there.
-/

namespace OMA.S_arxiv_2611_32124

def LocallyFiniteSupport {P R : Type} [LE P] [Zero R] (f : P → R) : Prop :=
  ∀ a : P, {b : P | b ≤ a ∧ f b ≠ 0}.Finite

noncomputable def conv {P R : Type} [Preorder P] [CommRing R]
    (d : (a : P) → Set.Iic a → P) (f g : P → R) (a : P) : R :=
  ∑ᶠ b : Set.Iic a, f b * g (d a b)

theorem main :
    ∀ (P R : Type) [PartialOrder P] [CommRing R] [Nontrivial R]
      (d : (a : P) → Set.Iic a → P),
      (∀ f g : P → R, LocallyFiniteSupport f → LocallyFiniteSupport g →
        ∀ a, conv d f g a = conv d g f a) ↔
      (∀ (a : P) (b : Set.Iic a), ∃ h : d a b ≤ a, d a ⟨d a b, h⟩ = b) := by
  sorry

end OMA.S_arxiv_2611_32124