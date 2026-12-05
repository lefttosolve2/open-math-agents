import OMAStatements.S_arxiv_2202_13259
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2202.13259`: Tensor product construction for mutually unbiased bases

Given two unbiased families `U₁ : Fin k → Matrix V V ℂ` and `U₂ : Fin k → Matrix W W ℂ`, form their
Kronecker product family `i ↦ U₁ i ⊗ₖ U₂ i` on `V × W`.

1. Unitarity follows from `(U₁ i ⊗ₖ U₂ i)ᴴ * (U₁ i ⊗ₖ U₂ i) = ((U₁ i)ᴴ * U₁ i) ⊗ₖ ((U₂ i)ᴴ * U₂ i) = 1 ⊗ₖ 1 = 1`.
2. For `i ≠ j` and indices `(a₁, a₂), (b₁, b₂) : V × W`, the cross Gram entry factors as
   `((U₁ i)ᴴ * U₁ j) a₁ b₁ * ((U₂ i)ᴴ * U₂ j) a₂ b₂`, whose norm is
   `(1 / √|V|) * (1 / √|W|) = 1 / √(|V × W|)`.
-/

namespace OMA.S_arxiv_2202_13259.ProofAux

open OMA.S_arxiv_2202_13259 (UnbiasedFamily)
open scoped Matrix Kronecker

private lemma main_proof : ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nonempty V] [Nonempty W] (k : ℕ),
    (∃ U, UnbiasedFamily V k U) → (∃ U, UnbiasedFamily W k U) →
    ∃ U, UnbiasedFamily (V × W) k U := by
  intro V W _ _ _ _ _ _ k ⟨U₁, hU₁_unit, hU₁_ub⟩ ⟨U₂, hU₂_unit, hU₂_ub⟩
  refine ⟨fun i => U₁ i ⊗ₖ U₂ i, ?_, ?_⟩
  · intro i
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    have h1 : (U₁ i)ᴴ * U₁ i = 1 := by
      simpa only [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU₁_unit i
    have h2 : (U₂ i)ᴴ * U₂ i = 1 := by
      simpa only [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU₂_unit i
    rw [h1, h2, Matrix.one_kronecker_one]
  · intro i j hij ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.kronecker_apply, norm_mul, hU₁_ub i j hij a₁ b₁, hU₂_ub i j hij a₂ b₂,
      Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      one_div_mul_one_div]

end OMA.S_arxiv_2202_13259.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_13259.main :=
  OMA.S_arxiv_2202_13259.ProofAux.main_proof
