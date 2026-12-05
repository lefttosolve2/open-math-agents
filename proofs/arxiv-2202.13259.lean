import OMAStatements.S_arxiv_2202_13259
import Mathlib

open scoped Kronecker Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_13259.main := by
  intro V W _ _ _ _ _ _ k h1 h2
  unfold OMA.S_arxiv_2202_13259.UnbiasedFamily at h1 h2
  obtain ⟨U1, hU1, hV⟩ := h1
  obtain ⟨U2, hU2, hW⟩ := h2
  refine ⟨fun i => U1 i ⊗ₖ U2 i, ?_⟩
  unfold OMA.S_arxiv_2202_13259.UnbiasedFamily
  refine ⟨fun i => Matrix.kronecker_mem_unitary (hU1 i) (hU2 i), ?_⟩
  rintro i j hij ⟨a, w⟩ ⟨b, w'⟩
  dsimp only
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.kroneckerMap_apply,
    norm_mul, hV i j hij, hW i j hij, Fintype.card_prod, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _)]
  ring
