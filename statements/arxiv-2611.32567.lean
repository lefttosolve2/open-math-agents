import Mathlib

/-!
# Determinants of block matrices by Schur complements

Source: https://arxiv.org/abs/2611.32567, Lemma 2.1,
by Subhendu Chakraborty and Iswar Mahato.

Factor the determinant of a square block matrix using the Schur
complement of either nonsingular diagonal block. The formulas are
stated over an arbitrary field.
-/

namespace OMA.S_arxiv_2611_32567

theorem main :
    ∀ (K : Type) [Field K] (m n : ℕ)
      (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin m) (Fin n) K)
      (C : Matrix (Fin n) (Fin m) K) (D : Matrix (Fin n) (Fin n) K),
      (A.det ≠ 0 →
        (Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det) ∧
      (D.det ≠ 0 →
        (Matrix.fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det) := by
  sorry

end OMA.S_arxiv_2611_32567