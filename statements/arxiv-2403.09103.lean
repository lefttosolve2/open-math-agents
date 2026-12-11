import Mathlib

/-!
# Trace pairings and left dual bases under the superinvolution

Saima Samchuck-Schnarch, *Affine Frobenius Brauer Categories*, Lemma 2.5.
https://arxiv.org/abs/2403.09103

The trace pairing of a symmetric involutive Frobenius superalgebra is
preserved by simultaneously applying the involution to both arguments.
Moving the involution between the two arguments then shows that taking
the left dual basis commutes with applying the involution.
-/

namespace OMA.S_arxiv_2403_09103

open Module

def IsLeftDual {k A ι : Type*} [Field k] [Ring A] [Algebra k A]
    (trace : A →ₗ[k] k) (b d : Basis ι k A) : Prop := by
  classical
  exact ∀ i j, trace (d i * b j) = if i = j then 1 else 0

theorem main : ∀ (k A : Type*) [Field k] [NeZero (2 : k)]
    [Ring A] [Algebra k A] [FiniteDimensional k A]
    (grade : ZMod 2 → Submodule k A) [GradedRing grade]
    (trace : A →ₗ[k] k) (s : A ≃ₗ[k] A)
    (_ : ∀ x, (∀ y, trace (x * y) = 0) → x = 0)
    (_ : ∀ x ∈ grade 1, trace x = 0)
    (_ : ∀ x, s (s x) = x)
    (_ : ∀ i x, x ∈ grade i → s x ∈ grade i)
    (_ : ∀ (i j : ZMod 2) (x y : A), x ∈ grade i → y ∈ grade j →
      trace (x * y) = (-1 : k) ^ (i.val * j.val) * trace (y * x))
    (_ : ∀ (i j : ZMod 2) (x y : A), x ∈ grade i → y ∈ grade j →
      s (x * y) = ((-1 : k) ^ (i.val * j.val)) • (s y * s x))
    (_ : ∀ x, trace (s x) = trace x),
    (∀ x y, trace (x * y) = trace (s x * s y)) ∧
    (∀ x y, trace (s x * y) = trace (x * s y)) ∧
    (∀ (ι : Type*) (b d : Basis ι k A), IsLeftDual trace b d →
      IsLeftDual trace (b.map s) (d.map s)) := by
  sorry

end OMA.S_arxiv_2403_09103
