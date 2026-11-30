import Mathlib

/-!
# The Galois matrix of a basis is invertible

Source: https://arxiv.org/abs/2611.34409, Proposition 2.3,
by Alfonso Di Bartolo, Francesco Paolo Di Fatta, and Gianmarco La Rosa.

For a finite Galois extension, evaluating a basis under the enumerated
Galois automorphisms gives a square matrix with nonzero determinant.
-/

namespace OMA.S_arxiv_2611_34409

noncomputable def galoisMatrix {F K ι : Type} [Field F] [Field K] [Algebra F K]
    (b : Module.Basis ι F K) (σ : ι ≃ (K ≃ₐ[F] K)) : Matrix ι ι K :=
  fun i j => σ j (b i)

theorem main :
    ∀ (F K ι : Type) [Field F] [Field K] [Algebra F K]
      [Module.Finite F K] [IsGalois F K] [Fintype ι] [DecidableEq ι]
      (b : Module.Basis ι F K) (σ : ι ≃ (K ≃ₐ[F] K)),
      (galoisMatrix b σ).det ≠ 0 := by
  sorry

end OMA.S_arxiv_2611_34409